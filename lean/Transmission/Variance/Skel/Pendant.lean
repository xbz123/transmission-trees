/-
  Pendant edges (variance proof v2, Lemma 4.1).

  After contracting the edges outside `R`, the term of a leaf `z` of the skeleton becomes the
  tree with a pendant edge attached at the node of the contracted tree where `z` hangs:
  * `pendO o T : WT (Option E)` is `T` (edges renamed `some e`) with a pendant edge `none`
    attached at the node `o` (`none` = the root, `some e` = the lower end of the edge `e`);
  * `clus R z W` is that node: the edge of `R` directly above the cluster of the upper end of `z`;
  * `V900_leaf_local`: keeping the leaf `z` (and contracting the rest outside `R`) with the
    length `v` on `z` (or `f z + v` if `z ∈ R`) is the same as the pendant of length `v`.
  Two trees have the same moments if their child lists agree up to order (`LEq`).
-/
import Transmission.Variance.Skel.Reduce

namespace Transmission
namespace WT

set_option linter.unusedSectionVars false

variable {E : Type*} {E' : Type*} {A : Type*} [CommRing A]

/-! ## Renaming edges -/


@[simp] lemma map_node (g : E → E') (cs) : map g (node cs) = node (mapL g cs) := by simp [map]
@[simp] lemma mapL_nil (g : E → E') : mapL g ([] : List (E × WT E)) = [] := by simp [mapL]
@[simp] lemma mapL_cons (g : E → E') (e : E) (d : WT E) (cs) :
    mapL g ((e, d) :: cs) = (g e, map g d) :: mapL g cs := by simp [mapL]
@[simp] lemma mapL_append (g : E → E') (cs ds : List (E × WT E)) :
    mapL g (cs ++ ds) = mapL g cs ++ mapL g ds := by
  induction cs with
  | nil => simp
  | cons p cs ih => obtain ⟨e, d⟩ := p; simp [ih]
@[simp] lemma kids_map (g : E → E') (d : WT E) : (map g d).kids = mapL g d.kids := by
  cases d; simp

mutual
lemma edges_map (g : E → E') : ∀ d : WT E, edges (map g d) = (edges d).map g
  | node cs => by simp only [map_node, edges_node]; exact edgesL_mapL g cs
lemma edgesL_mapL (g : E → E') : ∀ cs : List (E × WT E), edgesL (mapL g cs) = (edgesL cs).map g
  | [] => by simp
  | (e, d) :: cs => by simp [edges_map g d, edgesL_mapL g cs]
end

mutual
lemma map_congr {g g' : E → E'} : ∀ d : WT E, (∀ e ∈ edges d, g e = g' e) → map g d = map g' d
  | node cs, h => by simp only [map_node]; rw [mapL_congr cs (by simpa using h)]
lemma mapL_congr {g g' : E → E'} :
    ∀ cs : List (E × WT E), (∀ e ∈ edgesL cs, g e = g' e) → mapL g cs = mapL g' cs
  | [], _ => by simp
  | (e, d) :: cs, h => by
      simp only [mapL_cons]
      rw [h e (by simp), map_congr d (fun x hx => h x (by simp [hx])),
        mapL_congr cs (fun x hx => h x (by simp [hx]))]
end

mutual
lemma bsum_mapE (f : E' → A) (g : E → E') :
    ∀ d : WT E, bsum f (map g d) = bsum (fun e => f (g e)) d
  | node cs => by simp only [map_node, bsum_node]; exact bsumL_mapL f g cs
lemma bsumL_mapL (f : E' → A) (g : E → E') :
    ∀ cs : List (E × WT E), bsumL f (mapL g cs) = bsumL (fun e => f (g e)) cs
  | [] => by simp
  | (e, d) :: cs => by simp [bsum_mapE f g d, bsumL_mapL f g cs]
end

mutual
lemma m1_mapE (f : E' → A) (g : E → E') (n : A) :
    ∀ d : WT E, m1 f n (map g d) = m1 (fun e => f (g e)) n d
  | node cs => by simp only [map_node, m1_node]; exact m1L_mapL f g n cs
lemma m1L_mapL (f : E' → A) (g : E → E') (n : A) :
    ∀ cs : List (E × WT E), m1L f n (mapL g cs) = m1L (fun e => f (g e)) n cs
  | [] => by simp
  | (e, d) :: cs => by simp [bsum_mapE f g d, m1_mapE f g n d, m1L_mapL f g n cs]
end

mutual
lemma m2_mapE (f : E' → A) (g : E → E') (n : A) :
    ∀ d : WT E, m2 f n (map g d) = m2 (fun e => f (g e)) n d
  | node cs => by simp only [map_node, m2_node]; exact m2L_mapL f g n cs
lemma m2L_mapL (f : E' → A) (g : E → E') (n : A) :
    ∀ cs : List (E × WT E), m2L f n (mapL g cs) = m2L (fun e => f (g e)) n cs
  | [] => by simp
  | (e, d) :: cs => by
      simp [bsum_mapE f g d, m1_mapE f g n d, m2_mapE f g n d, m2L_mapL f g n cs]
end

theorem V900_mapE (f : E' → A) (g : E → E') (W : WT E) :
    V900 f (map g W) = V900 (fun e => f (g e)) W := by
  simp only [V900, npts, bsum_mapE, m1_mapE, m2_mapE]

/-! ## Same moments up to the order of the children -/

/-- Two forests with the same moments (for the labels `f`). -/
def LEq (f : E → A) (cs ds : List (E × WT E)) : Prop :=
  bsumL f cs = bsumL f ds ∧ ∀ n, m1L f n cs = m1L f n ds ∧ m2L f n cs = m2L f n ds

namespace LEq

variable {f : E → A}

lemma refl (cs : List (E × WT E)) : LEq f cs cs := ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

lemma of_eq {cs ds : List (E × WT E)} (h : cs = ds) : LEq f cs ds := h ▸ refl cs

lemma trans {cs ds es : List (E × WT E)} (h₁ : LEq f cs ds) (h₂ : LEq f ds es) :
    LEq f cs es :=
  ⟨h₁.1.trans h₂.1, fun n => ⟨(h₁.2 n).1.trans (h₂.2 n).1, (h₁.2 n).2.trans (h₂.2 n).2⟩⟩

lemma perm {cs ds : List (E × WT E)} (h : cs.Perm ds) : LEq f cs ds :=
  ⟨bsumL_perm f h, fun n => ⟨m1L_perm f n h, m2L_perm f n h⟩⟩

lemma append {cs ds cs' ds' : List (E × WT E)} (h : LEq f cs ds) (h' : LEq f cs' ds') :
    LEq f (cs ++ cs') (ds ++ ds') := by
  refine ⟨by simp [h.1, h'.1], fun n => ⟨by simp [(h.2 n).1, (h'.2 n).1], by
    simp [(h.2 n).2, (h'.2 n).2]⟩⟩

lemma cons (e : E) {cs ds cs' ds' : List (E × WT E)} (h : LEq f cs ds) (h' : LEq f cs' ds') :
    LEq f ((e, node cs) :: cs') ((e, node ds) :: ds') := by
  refine ⟨by simp [h.1, h'.1], fun n => ⟨by simp [h.1, (h.2 n).1, (h'.2 n).1], by
    simp [h.1, (h.2 n).1, (h.2 n).2, (h'.2 n).2]⟩⟩

lemma V900 {cs ds : List (E × WT E)} (h : LEq f cs ds) :
    WT.V900 f (node cs) = WT.V900 f (node ds) := by
  simp only [WT.V900, npts, bsum_node, m1_node, m2_node, h.1, (h.2 _).1, (h.2 _).2]

end LEq

/-! ## Edges of a contraction -/

section Contract

variable (R : E → Prop) [DecidablePred R]

lemma edges_eq_kids (d : WT E) : edges d = edgesL d.kids := by cases d; simp

@[simp] lemma edgesL_append (cs ds : List (E × WT E)) :
    edgesL (cs ++ ds) = edgesL cs ++ edgesL ds := by
  induction cs with
  | nil => simp
  | cons p cs ih => obtain ⟨e, d⟩ := p; simp [ih]

lemma contractL_cons' (e : E) (d : WT E) (cs : List (E × WT E)) :
    contractL R ((e, d) :: cs) =
      (if R e then [(e, contract R d)] else (contract R d).kids) ++ contractL R cs := by
  rw [contractL_cons]; split_ifs <;> simp

@[simp] lemma kids_contract (d : WT E) : (contract R d).kids = contractL R d.kids := by
  cases d; simp

variable {R}

@[simp] lemma edgesL_kids (d : WT E) : edgesL d.kids = edges d := by cases d; simp

mutual
lemma edges_contract : ∀ d : WT E, edges (contract R d) = (edges d).filter (fun e => decide (R e))
  | node cs => by simp only [contract_node, edges_node]; exact edgesL_contractL cs
lemma edgesL_contractL :
    ∀ cs : List (E × WT E), edgesL (contractL R cs) = (edgesL cs).filter (fun e => decide (R e))
  | [] => by simp
  | (e, d) :: cs => by
      rw [contractL_cons]
      by_cases h : R e
      · simp [h, edges_contract d, edgesL_contractL cs]
      · have hd := edges_contract d
        rw [edges_eq_kids, kids_contract] at hd
        simp [h, hd, edgesL_contractL cs]
end

lemma edges_contract_sub (d : WT E) (e : E) (h : e ∈ edges (contract R d)) : e ∈ edges d := by
  rw [edges_contract] at h; exact List.mem_of_mem_filter h

lemma edgesL_contractL_sub (cs : List (E × WT E)) (e : E) (h : e ∈ edgesL (contractL R cs)) :
    e ∈ edgesL cs := by
  rw [edgesL_contractL] at h; exact List.mem_of_mem_filter h

mutual
/-- Contraction only depends on the predicate on the edges of the tree. -/
lemma contract_congr {R' : E → Prop} [DecidablePred R'] :
    ∀ d : WT E, (∀ e ∈ edges d, (R e ↔ R' e)) → contract R d = contract R' d
  | node cs, h => by simp only [contract_node]; rw [contractL_congr cs (by simpa using h)]
lemma contractL_congr {R' : E → Prop} [DecidablePred R'] :
    ∀ cs : List (E × WT E), (∀ e ∈ edgesL cs, (R e ↔ R' e)) → contractL R cs = contractL R' cs
  | [], _ => by simp
  | (e, d) :: cs, h => by
      rw [contractL_cons', contractL_cons', contract_congr d (fun x hx => h x (by simp [hx])),
        contractL_congr cs (fun x hx => h x (by simp [hx]))]
      by_cases he : R e
      · simp [he, (h e (by simp)).mp he]
      · simp [he, show ¬R' e from fun h' => he ((h e (by simp)).mpr h')]
end

end Contract


/-! ## Pendant edges -/

section Pend

@[simp] lemma leavesL_append (cs ds : List (E × WT E)) :
    leavesL (cs ++ ds) = leavesL cs ++ leavesL ds := by
  induction cs with
  | nil => simp
  | cons p cs ih => obtain ⟨e, d⟩ := p; simp [ih]

@[simp] lemma leavesL_kids (d : WT E) : leavesL d.kids = leaves d := by cases d; simp

lemma leavesL_append_kids (d : WT E) (l : List (E × WT E)) :
    leavesL (d.kids ++ l) = leaves d ++ leavesL l := by simp

variable [DecidableEq E]

mutual
/-- Attach a pendant edge `none` at the lower end of the edge `o` (the other edges become
`some e`). -/
def pendT (o : E) : WT E → WT (Option E)
  | node cs => node (pendL o cs)
/-- Forest version. -/
def pendL (o : E) : List (E × WT E) → List (Option E × WT (Option E))
  | [] => []
  | (e, d) :: cs =>
      (some e, if e = o then node ((none, node []) :: mapL some d.kids) else pendT o d) ::
        pendL o cs
end

@[simp] lemma pendT_node (o : E) (cs) : pendT o (node cs) = node (pendL o cs) := by simp [pendT]
@[simp] lemma pendL_nil (o : E) : pendL o ([] : List (E × WT E)) = [] := by simp [pendL]
@[simp] lemma pendL_cons (o e : E) (d : WT E) (cs) :
    pendL o ((e, d) :: cs) =
      (some e, if e = o then node ((none, node []) :: mapL some d.kids) else pendT o d) ::
        pendL o cs := by simp [pendL]
@[simp] lemma pendL_append (o : E) (cs ds : List (E × WT E)) :
    pendL o (cs ++ ds) = pendL o cs ++ pendL o ds := by
  induction cs with
  | nil => simp
  | cons p cs ih => obtain ⟨e, d⟩ := p; simp [ih]

/-- Attach the pendant edge at the root (`none`) or below the edge `o` (`some o`). -/
def pendA : Option E → List (E × WT E) → List (Option E × WT (Option E))
  | none, cs => (none, node []) :: mapL some cs
  | some o, cs => pendL o cs

/-- The tree `W` with a pendant edge at the node `o`. -/
def pendO (o : Option E) (W : WT E) : WT (Option E) := node (pendA o W.kids)

/-- Labels of a tree with a pendant edge: `v` on the pendant edge. -/
def labO (f : E → A) (v : A) : Option E → A
  | none => v
  | some e => f e

@[simp] lemma labO_none (f : E → A) (v : A) : labO f v none = v := rfl
@[simp] lemma labO_some (f : E → A) (v : A) (e : E) : labO f v (some e) = f e := rfl
@[simp] lemma labO_comp_some (f : E → A) (v : A) : (fun e => labO f v (some e)) = f := rfl

mutual
lemma pendT_eq_map (o : E) : ∀ d : WT E, o ∉ edges d → pendT o d = map some d
  | node cs, h => by simp only [pendT_node, map_node]; rw [pendL_eq_mapL o cs (by simpa using h)]
lemma pendL_eq_mapL (o : E) : ∀ cs : List (E × WT E), o ∉ edgesL cs → pendL o cs = mapL some cs
  | [], _ => by simp
  | (e, d) :: cs, h => by
      simp only [edgesL_cons, List.mem_cons, List.mem_append, not_or] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [pendL_cons, mapL_cons, show e ≠ o from fun h' => h1 h'.symm, ite_false]
      rw [pendT_eq_map o d h2, pendL_eq_mapL o cs h3]
end

lemma pendA_append (c : Option E) (l₁ l₂ : List (E × WT E))
    (h : ∀ o, c = some o → o ∉ edgesL l₂) :
    pendA c (l₁ ++ l₂) = pendA c l₁ ++ mapL some l₂ := by
  cases c with
  | none => simp [pendA]
  | some o => simp [pendA, pendL_eq_mapL o l₂ (h o rfl)]

lemma mem_leavesL_cons {z e : E} {d : WT E} {cs : List (E × WT E)} :
    z ∈ leavesL ((e, d) :: cs) ↔
      (d.kids = [] ∧ z = e) ∨ (d.kids ≠ [] ∧ z ∈ leaves d) ∨ z ∈ leavesL cs := by
  rw [leavesL_cons, List.mem_append]
  by_cases h : d.kids = [] <;> simp [h]

lemma nodup_cons_iff {e : E} {d : WT E} {cs : List (E × WT E)} :
    (edgesL ((e, d) :: cs)).Nodup ↔
      e ∉ edges d ∧ e ∉ edgesL cs ∧ (edges d).Nodup ∧ (edgesL cs).Nodup ∧
        ∀ x ∈ edges d, x ∉ edgesL cs := by
  rw [edgesL_cons, List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, fun x hx hx' => h5 x hx x hx' rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2⟩, h3, h4, fun x hx y hy hxy => h5 x hx (hxy ▸ hy)⟩

/-! ### A pendant edge below a leaf edge: lengths add -/

section Chain

variable (f : E → A) (v : A) (z : E)

/-- `z`'s length increased by `v`. -/
def labAdd : E → A := fun e => if e = z then f z + v else f e

mutual
lemma chainT : ∀ d : WT E, (edges d).Nodup → (z ∈ leaves d ∨ z ∉ edges d) →
    bsum (labO f v) (pendT z d) = bsum (labAdd f v z) d ∧
      ∀ n, m1 (labO f v) n (pendT z d) = m1 (labAdd f v z) n d ∧
        m2 (labO f v) n (pendT z d) = m2 (labAdd f v z) n d
  | node cs, h1, h2 => by simpa using chainL cs (by simpa using h1) (by simpa using h2)
lemma chainL : ∀ cs : List (E × WT E), (edgesL cs).Nodup → (z ∈ leavesL cs ∨ z ∉ edgesL cs) →
    bsumL (labO f v) (pendL z cs) = bsumL (labAdd f v z) cs ∧
      ∀ n, m1L (labO f v) n (pendL z cs) = m1L (labAdd f v z) n cs ∧
        m2L (labO f v) n (pendL z cs) = m2L (labAdd f v z) n cs
  | [], _, _ => by simp
  | (e, d) :: cs, hnd, hz => by
      obtain ⟨hed, hecs, hndd, hndcs, hdcs⟩ := nodup_cons_iff.mp hnd
      by_cases hze : e = z
      · subst hze
        have hk : d.kids = [] := by
          rcases hz with hz | hz
          · rcases mem_leavesL_cons.mp hz with h | h | h
            · exact h.1
            · exact absurd (leaves_sub_edges d e h.2) hed
            · exact absurd (leavesL_sub_edgesL cs e h) hecs
          · exact absurd (by simp) hz
        have hrest : pendL e cs = mapL some cs := pendL_eq_mapL e cs hecs
        have hne : ∀ x ∈ edgesL cs, labAdd f v e x = f x := fun x hx => by
          simp [labAdd, show x ≠ e from fun h => hecs (h ▸ hx)]
        have hcs_b : bsumL (labAdd f v e) cs = bsumL f cs := bsumL_congr cs hne
        have hcs_1 : ∀ n, m1L (labAdd f v e) n cs = m1L f n cs := fun n => m1L_congr n cs hne
        have hcs_2 : ∀ n, m2L (labAdd f v e) n cs = m2L f n cs := fun n => m2L_congr n cs hne
        have hd : d = node [] := by rw [← node_kids d, hk]
        subst hd
        simp only [pendL_cons, ite_true, kids_node, mapL_nil, hrest, bsumL_cons, bsumL_mapL,
          labO_comp_some, m1L_cons, m1L_mapL, m2L_cons, m2L_mapL, hcs_b, hcs_1, hcs_2,
          labO_some, labO_none, bsum_node, bsumL_nil, m1_node, m1L_nil, m2_node, m2L_nil]
        refine ⟨?_, fun n => ⟨?_, ?_⟩⟩
        · simp only [labAdd, ite_true, cB]; ring
        · simp only [labAdd, ite_true, c1, cB]; ring
        · simp only [labAdd, ite_true, c2, c1, cB]; ring
      · have hzd : z ∈ leaves d ∨ z ∉ edges d := by
          rcases hz with hz | hz
          · rcases mem_leavesL_cons.mp hz with h | h | h
            · exact absurd h.2.symm hze
            · exact Or.inl h.2
            · exact Or.inr fun h' => hdcs z h' (leavesL_sub_edgesL cs z h)
          · exact Or.inr fun h' => hz (by simp [h'])
        have hzcs : z ∈ leavesL cs ∨ z ∉ edgesL cs := by
          rcases hz with hz | hz
          · rcases mem_leavesL_cons.mp hz with h | h | h
            · exact absurd h.2.symm hze
            · exact Or.inr fun h' => hdcs z (leaves_sub_edges d z h.2) h'
            · exact Or.inl h
          · exact Or.inr fun h' => hz (by simp [h'])
        obtain ⟨b1, b2⟩ := chainT d hndd hzd
        obtain ⟨d1, d2⟩ := chainL cs hndcs hzcs
        have hl : labAdd f v z e = f e := by simp [labAdd, hze]
        simp only [pendL_cons, hze, ite_false, bsumL_cons, m1L_cons, m2L_cons, labO_some, hl,
          b1, d1]
        refine ⟨by first | rfl | trivial, fun n => ⟨?_, ?_⟩⟩
        · rw [(b2 n).1, (d2 n).1]
        · rw [(b2 n).1, (b2 n).2, (d2 n).2]
end

/-- A pendant edge of length `v` below the leaf edge `z` = adding `v` to the length of `z`. -/
theorem V900_pend_leaf (W : WT E) (hnd : (edges W).Nodup) (hz : z ∈ leaves W) :
    V900 (labO f v) (pendO (some z) W) = V900 (labAdd f v z) W := by
  obtain ⟨cs⟩ := W
  obtain ⟨h1, h2⟩ := chainT f v z (node cs) hnd (Or.inl hz)
  simp only [pendO, pendA, kids_node, V900, npts, bsum_node, m1_node, m2_node,
    pendT_node] at h1 h2 ⊢
  rw [h1, (h2 _).1, (h2 _).2]

end Chain

/-! ### Keeping a leaf in a contraction = a pendant edge -/

section Surgery

variable (R : E → Prop) [DecidablePred R] (z : E)


@[simp] lemma clus_node (cs) : clus R z (node cs) = clusL R z cs := by simp [clus]
@[simp] lemma clusL_nil : clusL R z ([] : List (E × WT E)) = none := by simp [clusL]
lemma clusL_cons (e : E) (d : WT E) (cs) :
    clusL R z ((e, d) :: cs) =
      if e = z then none
      else if z ∈ edges d then (clus R z d).elim (if R e then some e else none) some
      else clusL R z cs := by simp [clusL]

mutual
lemma clus_mem : ∀ d : WT E, ∀ o, clus R z d = some o → o ∈ edges d
  | node cs, o, h => by simpa using clusL_mem cs o (by simpa using h)
lemma clusL_mem : ∀ cs : List (E × WT E), ∀ o, clusL R z cs = some o → o ∈ edgesL cs
  | [], o, h => by simp at h
  | (e, d) :: cs, o, h => by
      rw [clusL_cons] at h
      by_cases h1 : e = z
      · simp [h1] at h
      · by_cases h2 : z ∈ edges d
        · rw [if_neg h1, if_pos h2] at h
          cases hc : clus R z d with
          | none =>
            rw [hc, Option.elim_none] at h
            by_cases hRe : R e
            · rw [if_pos hRe, Option.some.injEq] at h; subst h; simp
            · rw [if_neg hRe] at h; cases h
          | some o' =>
            rw [hc, Option.elim_some, Option.some.injEq] at h
            subst h
            simp [clus_mem d o' hc]
        · rw [if_neg h1, if_neg h2] at h
          simp [clusL_mem cs o h]
end

/-- Rename the edges `e ↦ some e`, except `z ↦ none`. -/
def gz (e : E) : Option E := if e = z then none else some e

lemma mapL_gz (l : List (E × WT E)) (h : z ∉ edgesL l) : mapL (gz z) l = mapL some l :=
  mapL_congr l fun x hx => by simp [gz, show x ≠ z from fun h' => h (h' ▸ hx)]

lemma contractL_or (l : List (E × WT E)) (h : z ∉ edgesL l) :
    contractL (fun e => R e ∨ e = z) l = contractL R l :=
  (contractL_congr l fun x hx => by
    simp [show x ≠ z from fun h' => h (h' ▸ hx)]).symm

mutual
theorem surgT (f : Option E → A) : ∀ d : WT E, (edges d).Nodup → z ∈ leaves d → ¬R z →
    LEq f (mapL (gz z) (contractL (fun e => R e ∨ e = z) d.kids))
      (pendA (clus R z d) (contractL R d.kids))
  | node cs, h1, h2, h3 => by simpa using surgL f cs (by simpa using h1) (by simpa using h2) h3
theorem surgL (f : Option E → A) : ∀ cs : List (E × WT E), (edgesL cs).Nodup → z ∈ leavesL cs →
    ¬R z →
    LEq f (mapL (gz z) (contractL (fun e => R e ∨ e = z) cs)) (pendA (clusL R z cs) (contractL R cs))
  | [], _, h, _ => by simp at h
  | (e, d) :: cs, hnd, hz, hRz => by
      obtain ⟨hed, hecs, hndd, hndcs, hdcs⟩ := nodup_cons_iff.mp hnd
      by_cases hze : e = z
      · subst hze
        have hk : d.kids = [] := by
          rcases mem_leavesL_cons.mp hz with h | h | h
          · exact h.1
          · exact absurd (leaves_sub_edges d e h.2) hed
          · exact absurd (leavesL_sub_edgesL cs e h) hecs
        have hd : d = node [] := by rw [← node_kids d, hk]
        subst hd
        apply LEq.of_eq
        have hc : e ∉ edgesL (contractL R cs) := fun h => hecs (edgesL_contractL_sub cs _ h)
        rw [contractL_cons', contractL_cons', clusL_cons, if_pos rfl, contractL_or R e cs hecs]
        simp only [or_true, ite_true, hRz, ite_false, List.singleton_append, mapL_cons,
          contract_node, contractL_nil, kids_node, List.nil_append, pendA, mapL_gz e _ hc, gz,
          map_node, mapL_nil]
      · have hR' : (R e ∨ e = z) ↔ R e := by simp [hze]
        by_cases hzd : z ∈ edges d
        · have hzl : z ∈ leaves d := by
            rcases mem_leavesL_cons.mp hz with h | h | h
            · exact absurd h.2.symm hze
            · exact h.2
            · exact absurd (leavesL_sub_edgesL cs z h) (hdcs z hzd)
          have hzcs : z ∉ edgesL cs := hdcs z hzd
          have hc : z ∉ edgesL (contractL R cs) := fun h => hzcs (edgesL_contractL_sub cs _ h)
          have ih := surgT f d hndd hzl hRz
          rw [contractL_cons', contractL_cons', clusL_cons, if_neg hze, if_pos hzd,
            contractL_or R z cs hzcs, mapL_append, mapL_gz z _ hc]
          obtain ⟨ds⟩ := d
          by_cases hRe : R e
          · have hoe : ∀ o, (clus R z (node ds)).elim (if R e then some e else none) some =
                some o → o ∉ edgesL (contractL R cs) := by
              intro o ho h'
              have h'' := edgesL_contractL_sub cs _ h'
              cases hcl : clus R z (node ds) with
              | none =>
                rw [hcl] at ho; simp only [Option.elim, hRe, ite_true, Option.some.injEq] at ho
                subst ho; exact hecs h''
              | some o' =>
                rw [hcl] at ho; simp only [Option.elim, Option.some.injEq] at ho
                subst ho; exact hdcs _ (clus_mem R z _ _ hcl) h''
            rw [pendA_append _ _ _ hoe]
            simp only [show R e ∨ e = z from Or.inl hRe, hRe, ite_true, List.singleton_append,
              mapL_cons, gz, hze, ite_false, contract_node, map_node, List.cons_append]
            refine LEq.append ?_ (LEq.refl _)
            cases hcl : clus R z (node ds) with
            | none =>
              rw [hcl] at ih
              simp only [Option.elim, pendA, pendL_cons, ite_true, kids_node, pendL_nil]
              simpa [pendA, gz, hze] using LEq.cons (some e) ih (LEq.refl [])
            | some o =>
              rw [hcl] at ih
              have hoe' : e ≠ o := fun h => hed (h ▸ clus_mem R z _ o hcl)
              simp only [Option.elim, pendA, pendL_cons, hoe', ite_false, pendT_node, pendL_nil]
              simpa [pendA, gz, hze] using LEq.cons (some e) ih (LEq.refl [])
          · have hoe : ∀ o, (clus R z (node ds)).elim (if R e then some e else none) some =
                some o → o ∉ edgesL (contractL R cs) := by
              intro o ho h'
              have h'' := edgesL_contractL_sub cs _ h'
              cases hcl : clus R z (node ds) with
              | none =>
                rw [hcl] at ho; simp [Option.elim, hRe] at ho
              | some o' =>
                rw [hcl] at ho; simp only [Option.elim, Option.some.injEq] at ho
                subst ho; exact hdcs _ (clus_mem R z _ _ hcl) h''
            rw [pendA_append _ _ _ hoe]
            simp only [show ¬(R e ∨ e = z) from fun h => hRe (hR'.mp h), hRe, ite_false,
              kids_contract, kids_node]
            refine LEq.append ?_ (LEq.refl _)
            cases hcl : clus R z (node ds) with
            | none => rw [hcl] at ih; simpa [Option.elim, hze] using ih
            | some o => rw [hcl] at ih; simpa [Option.elim, hze] using ih
        · have hzcs : z ∈ leavesL cs := by
            rcases mem_leavesL_cons.mp hz with h | h | h
            · exact absurd h.2.symm hze
            · exact absurd (leaves_sub_edges d z h.2) hzd
            · exact h
          have ih := surgL f cs hndcs hzcs hRz
          have hfront : contract (fun e => R e ∨ e = z) d = contract R d :=
            (contract_congr d fun x hx => by
              simp [show x ≠ z from fun h' => hzd (h' ▸ hx)]).symm
          have hzf : z ∉ edgesL (if R e then [(e, contract R d)] else (contract R d).kids) := by
            intro h
            split_ifs at h
            · simp only [edgesL_cons, edgesL_nil, List.append_nil, List.mem_cons] at h
              rcases h with h | h
              · exact hze h.symm
              · exact hzd (edges_contract_sub d z h)
            · rw [edgesL_kids] at h; exact hzd (edges_contract_sub d z h)
          have hif : (if (R e ∨ e = z) then [(e, contract R d)] else (contract R d).kids) =
              (if R e then [(e, contract R d)] else (contract R d).kids) := by
            simp only [hR']
          rw [contractL_cons', contractL_cons', clusL_cons, if_neg hze, if_neg hzd, hfront, hif,
            mapL_append, mapL_gz z _ hzf]
          cases hcl : clusL R z cs with
          | none =>
            rw [hcl] at ih
            simp only [pendA, mapL_append] at ih ⊢
            refine LEq.trans (LEq.append (LEq.refl _) ih) (LEq.perm ?_)
            exact List.perm_middle
          | some o =>
            rw [hcl] at ih
            have ho : o ∉ edgesL (if R e then [(e, contract R d)] else (contract R d).kids) := by
              intro h
              have hocs := clusL_mem R z cs o hcl
              split_ifs at h
              · simp only [edgesL_cons, edgesL_nil, List.append_nil, List.mem_cons] at h
                rcases h with h | h
                · exact hecs (h ▸ hocs)
                · exact hdcs o (edges_contract_sub d o h) hocs
              · rw [edgesL_kids] at h; exact hdcs o (edges_contract_sub d o h) hocs
            simp only [pendA, pendL_append, pendL_eq_mapL o _ ho] at ih ⊢
            exact LEq.append (LEq.refl _) ih
end

mutual
lemma leaves_contract_of : ∀ d : WT E, R z → z ∈ leaves d → z ∈ leaves (contract R d)
  | node cs, h1, h2 => by simpa using leavesL_contractL_of cs h1 (by simpa using h2)
lemma leavesL_contractL_of : ∀ cs : List (E × WT E), R z → z ∈ leavesL cs →
    z ∈ leavesL (contractL R cs)
  | [], _, h => by simp at h
  | (e, d) :: cs, hR, hz => by
      rw [contractL_cons]
      rcases mem_leavesL_cons.mp hz with h | h | h
      · obtain ⟨hk, rfl⟩ := h
        have hd : d = node [] := by rw [← node_kids d, hk]
        subst hd
        simp [hR]
      · split_ifs with hRe
        · have := leaves_contract_of d hR h.2
          rw [mem_leavesL_cons]
          by_cases hk : (contract R d).kids = []
          · rw [← node_kids (contract R d), hk] at this; simp at this
          · exact Or.inr (Or.inl ⟨hk, this⟩)
        · have := leaves_contract_of d hR h.2
          rw [leavesL_append_kids]
          exact List.mem_append_left _ this
      · have := leavesL_contractL_of cs hR h
        split_ifs
        · rw [mem_leavesL_cons]; exact Or.inr (Or.inr this)
        · rw [leavesL_append_kids]; exact List.mem_append_right _ this
end


/-- **Keeping a leaf in a contraction is a pendant edge.** The leaf edge `z` with length `v`
(or `f z + v` if `z ∈ R`) in the contraction to `R ∪ {z}` = the contraction to `R` with a pendant
edge of length `v` at the node where `z` hangs. -/
theorem V900_leaf_local (f : E → A) (v : A) (W : WT E) (hnd : (edges W).Nodup)
    (hz : z ∈ leaves W) :
    V900 (fun e => if e = z then (if R z then f z + v else v) else f e)
        (contract (fun e => R e ∨ e = z) W) =
      V900 (labO f v) (pendO (clusW R z W) (contract R W)) := by
  by_cases hRz : R z
  · have hc : contract (fun e => R e ∨ e = z) W = contract R W :=
      (contract_congr W fun x _ => by by_cases h : x = z <;> simp [h, hRz]).symm
    have hzl : z ∈ leaves (contract R W) := leaves_contract_of R z W hRz hz
    have hnd' : (edges (contract R W)).Nodup := by
      rw [edges_contract]; exact hnd.filter _
    rw [hc, show clusW R z W = some z from if_pos hRz, V900_pend_leaf f v z _ hnd' hzl]
    congr 1
    funext e
    simp [labAdd, hRz]
  · obtain ⟨cs⟩ := W
    have h := surgT R z (labO f v) (node cs) hnd hz hRz
    rw [show clusW R z (node cs) = clus R z (node cs) from if_neg hRz, pendO]
    simp only [kids_node, contract_node] at h ⊢
    rw [← h.V900, ← map_node, V900_mapE]
    congr 1
    funext e
    by_cases h' : e = z <;> simp [gz, h', hRz]

end Surgery

end Pend


end WT
end Transmission
