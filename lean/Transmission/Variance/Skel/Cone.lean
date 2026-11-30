/-
  Pair coordinates (variance proof v2, Lemma 3.1), in a discrete form.

  Write the edges of the root branches one after another, each edge `e` repeated `2 x_e` times
  (`2S` entries, `S = Σ x_e`), and pair the entry at position `u` with the one at `u + S`.
  Every branch occupies a block of at most `S` consecutive positions (centroid condition), so the
  two entries of a pair lie in different branches, the first one in the earlier branch; and every
  edge `e` occurs in exactly `2 x_e` pair slots.  Hence `x = Σ_q ½ (1_{q.1} + 1_{q.2})`.
-/
import Transmission.Variance.Skel.C0Skel

namespace Transmission

open WT

/-! ## The layout -/

section Layout

variable {α : Type*}

/-- Tag the entries of the `k`-th block with `i + k`. -/
def tagB : ℕ → List (List α) → List (ℕ × α)
  | _, [] => []
  | i, b :: bs => b.map (fun x => (i, x)) ++ tagB (i + 1) bs

lemma tagB_ge : ∀ (i : ℕ) (bs : List (List α)), ∀ p ∈ tagB i bs, i ≤ p.1
  | _, [], p, h => by simp [tagB] at h
  | i, b :: bs, p, h => by
      simp only [tagB, List.mem_append, List.mem_map] at h
      rcases h with ⟨x, _, rfl⟩ | h
      · exact le_rfl
      · exact Nat.le_of_succ_le (tagB_ge (i + 1) bs p h)

lemma tagB_sorted : ∀ (i : ℕ) (bs : List (List α)),
    ((tagB i bs).map Prod.fst).Pairwise (· ≤ ·)
  | _, [] => by simp [tagB]
  | i, b :: bs => by
      simp only [tagB, List.map_append]
      rw [List.pairwise_append]
      refine ⟨?_, tagB_sorted (i + 1) bs, ?_⟩
      · rw [List.map_map, List.pairwise_map]
        exact List.pairwise_of_forall (fun _ _ => le_rfl)
      · intro x hx y hy
        rw [List.map_map] at hx
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        show i ≤ p.1
        exact Nat.le_of_succ_le (tagB_ge _ _ p hp)

lemma tagB_countP (h j : ℕ) : ∀ (i : ℕ) (bs : List (List α)), (∀ b ∈ bs, b.length ≤ h) →
    (tagB i bs).countP (fun p => p.1 = j) ≤ h
  | _, [], _ => by simp [tagB]
  | i, b :: bs, hb => by
      simp only [tagB, List.countP_append]
      by_cases hij : i = j
      · subst hij
        have h1 : (b.map fun x => (i, x)).countP (fun p => p.1 = i) = b.length := by
          rw [List.countP_eq_length.mpr (by simp)]; simp
        have h2 : (tagB (i + 1) bs).countP (fun p => p.1 = i) = 0 := by
          rw [List.countP_eq_zero]
          intro p hp
          have := tagB_ge _ _ p hp
          simp only [decide_eq_true_eq]
          omega
        rw [h1, h2, add_zero]
        exact hb b List.mem_cons_self
      · have h1 : (b.map fun x => (i, x)).countP (fun p => p.1 = j) = 0 := by
          rw [List.countP_eq_zero]
          intro p hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          simpa using hij
        rw [h1, zero_add]
        exact tagB_countP h j (i + 1) bs (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'))

lemma tagB_mem : ∀ (i : ℕ) (bs : List (List α)), ∀ p ∈ tagB i bs,
    ∃ k, ∃ hk : k < bs.length, p.1 = i + k ∧ p.2 ∈ bs[k]
  | _, [], p, h => by simp [tagB] at h
  | i, b :: bs, p, h => by
      simp only [tagB, List.mem_append, List.mem_map] at h
      rcases h with ⟨x, hx, rfl⟩ | h
      · exact ⟨0, by simp, by simp, by simpa using hx⟩
      · obtain ⟨k, hk, h1, h2⟩ := tagB_mem (i + 1) bs p h
        exact ⟨k + 1, by simpa using hk, by omega, by simpa using h2⟩

lemma tagB_snd : ∀ (i : ℕ) (bs : List (List α)), (tagB i bs).map Prod.snd = bs.flatten
  | _, [] => by simp [tagB]
  | i, b :: bs => by
      simp only [tagB, List.map_append, List.map_map, tagB_snd (i + 1) bs, List.flatten_cons]
      congr 1
      exact List.map_id' b

/-- **The two halves of a sorted layout pair entries of different blocks.** -/
theorem pair_layout (L : List (ℕ × α)) (h : ℕ) (hlen : L.length = 2 * h)
    (hsort : (L.map Prod.fst).Pairwise (· ≤ ·)) (hcnt : ∀ j, L.countP (fun p => p.1 = j) ≤ h) :
    ∀ q ∈ (L.take h).zip (L.drop h), q.1.1 < q.2.1 := by
  intro q hq
  obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hq
  have hu' : u < h := by simp only [List.length_zip, List.length_take, List.length_drop] at hu; omega
  rw [List.getElem_zip, List.getElem_take, List.getElem_drop]
  have hmono : ∀ (v w : ℕ) (hv : v < L.length) (hw : w < L.length), v ≤ w → L[v].1 ≤ L[w].1 := by
    intro v w hv hw hvw
    rcases hvw.lt_or_eq with hlt | rfl
    · have := List.pairwise_iff_getElem.mp hsort v w (by simpa using hv) (by simpa using hw) hlt
      simpa using this
    · exact le_rfl
  have hle := hmono u (h + u) (by omega) (by omega) (by omega)
  refine lt_of_le_of_ne hle fun heq => ?_
  dsimp only at heq
  have hsub : ((L.drop u).take (h + 1)).Sublist L :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hWlen : ((L.drop u).take (h + 1)).length = h + 1 := by
    simp only [List.length_take, List.length_drop, hlen]; omega
  have hall : ∀ p ∈ (L.drop u).take (h + 1), p.1 = (L[u]'(by omega)).1 := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hp
    have hv' : v < h + 1 := hWlen ▸ hv
    simp only [List.getElem_take, List.getElem_drop]
    have h1 := hmono u (u + v) (by omega) (by omega) (by omega)
    have h2 := hmono (u + v) (h + u) (by omega) (by omega) (by omega)
    omega
  have hc : ((L.drop u).take (h + 1)).countP (fun p => p.1 = (L[u]'(by omega)).1) = h + 1 := by
    rw [List.countP_eq_length.mpr (fun p hp => by simpa using hall p hp), hWlen]
  have h3 : ((L.drop u).take (h + 1)).countP (fun p => decide (p.1 = (L[u]'(by omega)).1)) ≤
      L.countP (fun p => decide (p.1 = (L[u]'(by omega)).1)) := hsub.countP_le
  have h4 := hcnt (L[u]'(by omega)).1
  omega

/-- Each entry of the layout is used exactly once. -/
theorem pair_sum {M : Type*} [AddCommMonoid M] (L : List (ℕ × α)) (h : ℕ)
    (hlen : L.length = 2 * h) (g : ℕ × α → M) :
    (((L.take h).zip (L.drop h)).map fun q => g q.1 + g q.2).sum = (L.map g).sum := by
  have hl : (L.take h).length = (L.drop h).length := by
    simp only [List.length_take, List.length_drop, hlen]; omega
  rw [List.sum_map_add]
  have e1 : (((L.take h).zip (L.drop h)).map fun q => g q.1) = (L.take h).map g := by
    rw [show (fun q : (ℕ × α) × (ℕ × α) => g q.1) = g ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip hl.le]
  have e2 : (((L.take h).zip (L.drop h)).map fun q => g q.2) = (L.drop h).map g := by
    rw [show (fun q : (ℕ × α) × (ℕ × α) => g q.2) = g ∘ Prod.snd from rfl, ← List.map_map,
      List.map_snd_zip hl.ge]
  rw [e1, e2, ← List.sum_append, ← List.map_append, List.take_append_drop]

end Layout

/-! ## Pairs of edges at the centroid -/

section Tree

variable {E : Type*} [DecidableEq E]

mutual
lemma bsum_eq_sum {A : Type*} [CommRing A] (f : E → A) :
    ∀ d : WT E, bsum f d = ((edges d).map f).sum
  | node cs => by simp only [bsum_node, edges_node]; exact bsumL_eq_sum f cs
lemma bsumL_eq_sum {A : Type*} [CommRing A] (f : E → A) :
    ∀ cs : List (E × WT E), bsumL f cs = ((edgesL cs).map f).sum
  | [] => by simp
  | (e, d) :: cs => by
      simp only [bsumL_cons, edgesL_cons, cB, bsum_eq_sum f d, bsumL_eq_sum f cs, List.map_cons,
        List.map_append, List.sum_cons, List.sum_append]
end

lemma bsum_lenQ (x : E → ℕ) (d : WT E) : bsum (lenQ x) d = (((edges d).map x).sum : ℚ) := by
  rw [bsum_eq_sum, Nat.cast_list_sum, List.map_map]; rfl

/-- The edges of a root branch. -/
def brE (p : E × WT E) : List E := p.1 :: edges p.2

lemma edgesL_eq_flatten : ∀ cs : List (E × WT E), edgesL cs = (cs.map brE).flatten
  | [] => by simp
  | (e, d) :: cs => by simp [brE, edgesL_eq_flatten cs]

/-- Every edge repeated `2 x_e` times. -/
def rep2 (x : E → ℕ) (l : List E) : List E := l.flatMap fun e => List.replicate (2 * x e) e

lemma rep2_append (x : E → ℕ) (l l' : List E) : rep2 x (l ++ l') = rep2 x l ++ rep2 x l' := by
  simp [rep2]

lemma length_rep2 (x : E → ℕ) : ∀ l : List E, (rep2 x l).length = 2 * (l.map x).sum
  | [] => by simp [rep2]
  | e :: l => by
      have := length_rep2 x l
      simp only [rep2, List.flatMap_cons, List.length_append, List.length_replicate,
        List.map_cons, List.sum_cons] at this ⊢
      rw [this]; ring

lemma mem_rep2 (x : E → ℕ) {l : List E} {e : E} (h : e ∈ rep2 x l) : e ∈ l := by
  simp only [rep2, List.mem_flatMap, List.mem_replicate] at h
  obtain ⟨e', he', _, rfl⟩ := h
  exact he'

lemma rep2_flatten (x : E → ℕ) : ∀ ls : List (List E),
    (ls.map (rep2 x)).flatten = rep2 x ls.flatten
  | [] => by simp [rep2]
  | l :: ls => by simp [rep2_flatten x ls, rep2_append]

lemma sum_rep2 (x : E → ℕ) (e : E) : ∀ l : List E,
    ((rep2 x l).map fun e' => if e' = e then (1 : ℚ) else 0).sum =
      ((l.map fun e' => if e' = e then (2 * x e : ℚ) else 0)).sum
  | [] => by simp [rep2]
  | e' :: l => by
      have := sum_rep2 x e l
      simp only [rep2, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at this ⊢
      rw [this, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      by_cases h : e' = e
      · subst h; simp
      · simp [h]

lemma sum_ite_nodup (c : ℚ) {e : E} : ∀ l : List E, l.Nodup → e ∈ l →
    ((l.map fun e' => if e' = e then c else 0)).sum = c
  | [], _, h => absurd h List.not_mem_nil
  | e' :: l, hnd, h => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases he : e' = e
      · subst he
        have : ((l.map fun e'' => if e'' = e' then c else 0)).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          rw [if_neg (fun h' : z = e' => hnd.1 (h' ▸ hz))]
        rw [if_pos rfl, this, add_zero]
      · rw [if_neg he, zero_add]
        exact sum_ite_nodup c l hnd.2 (by simpa [Ne.symm he] using h)

/-- **Pair coordinates.** At a unique centroid (every root branch has at most half the length),
the edges can be paired across branches, the earlier branch first, so that every edge `e` occurs
in exactly `2 x_e` pair slots. -/
theorem cone_pairs (ks : List (E × WT E)) (x : E → ℕ) (hnd : (edgesL ks).Nodup)
    (hcent : ∀ p ∈ ks, 2 * (lenQ x p.1 + bsum (lenQ x) p.2) ≤ bsum (lenQ x) (node ks)) :
    ∃ ps : List ((ℕ × E) × (ℕ × E)),
      (∀ q ∈ ps, q.1.1 < q.2.1 ∧ (∃ h : q.1.1 < ks.length, q.1.2 ∈ brE ks[q.1.1]) ∧
        (∃ h : q.2.1 < ks.length, q.2.2 ∈ brE ks[q.2.1])) ∧
      ∀ e ∈ edgesL ks,
        (ps.map fun q => (if q.1.2 = e then (1 : ℚ) else 0) + (if q.2.2 = e then 1 else 0)).sum =
          2 * x e := by
  set h := ((edgesL ks).map x).sum with hh
  set bs := ks.map fun p => rep2 x (brE p) with hbs
  set L := tagB 0 bs with hL
  have hsnd : L.map Prod.snd = rep2 x (edgesL ks) := by
    rw [hL, tagB_snd, hbs, edgesL_eq_flatten, ← rep2_flatten, List.map_map]; rfl
  have hlen : L.length = 2 * h := by
    rw [← List.length_map (f := Prod.snd), hsnd, length_rep2]
  have hblk : ∀ b ∈ bs, b.length ≤ h := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    have := hcent p hp
    rw [bsum_lenQ, bsum_lenQ, edges_node, lenQ] at this
    have h1 : 2 * (x p.1 + ((edges p.2).map x).sum) ≤ h := by rw [hh]; exact_mod_cast this
    rw [length_rep2]
    simpa [brE] using h1
  refine ⟨(L.take h).zip (L.drop h), fun q hq => ?_, fun e he => ?_⟩
  · have hlt := pair_layout L h hlen (tagB_sorted 0 bs) (fun j => tagB_countP h j 0 bs hblk) q hq
    have hm1 : q.1 ∈ L := List.mem_of_mem_take (List.of_mem_zip hq).1
    have hm2 : q.2 ∈ L := List.mem_of_mem_drop (List.of_mem_zip hq).2
    obtain ⟨k1, hk1, e1, m1⟩ := tagB_mem 0 bs q.1 hm1
    obtain ⟨k2, hk2, e2, m2⟩ := tagB_mem 0 bs q.2 hm2
    simp only [zero_add] at e1 e2
    have hk1' : k1 < ks.length := by simpa [hbs] using hk1
    have hk2' : k2 < ks.length := by simpa [hbs] using hk2
    refine ⟨hlt, ⟨e1 ▸ hk1', ?_⟩, ⟨e2 ▸ hk2', ?_⟩⟩
    · have := mem_rep2 x (by simpa [hbs] using m1)
      simp only [e1]; exact this
    · have := mem_rep2 x (by simpa [hbs] using m2)
      simp only [e2]; exact this
  · have := pair_sum L h hlen (fun p => if p.2 = e then (1 : ℚ) else 0)
    rw [this]
    rw [show (L.map fun p => if p.2 = e then (1 : ℚ) else 0) =
      (L.map Prod.snd).map (fun e' => if e' = e then (1 : ℚ) else 0) by rw [List.map_map]; rfl,
      hsnd, sum_rep2, sum_ite_nodup _ _ hnd he]

end Tree

end Transmission
