/-
  Locality of the leaf terms at an arbitrary node.

  For a monomial `x^m` supported in `R`, the coefficient of `x^m` in the leaf term
    `Φ_o(T) = Δ900(n) − V900(T) + V900(T with a pendant edge of length −1 at o)`
  equals that of `Φ_{o'}(contract R T)`, where `o' = clusK R T o` is the node of the contraction
  containing `o` (`coeff_phiR_local`).  Proof: kill the variables outside `R`; the pendant edge
  `none` is a leaf of `pendO o T`, so the leaf surgery `V900_leaf_local` applies.
-/
import Transmission.Variance.Skel.DegCheck
import Transmission.Variance.Skel.Poly

namespace Transmission

open WT MvPolynomial

set_option linter.unusedSectionVars false

variable {E : Type*} [DecidableEq E]

/-! ## Contraction and renaming -/

section Rename

variable {E' : Type*} (R' : E' → Prop) [DecidablePred R'] (g : E → E')

mutual
lemma contract_map : ∀ d : WT E, contract R' (map g d) = map g (contract (fun e => R' (g e)) d)
  | node cs => by simp only [map_node, contract_node]; rw [contractL_mapL cs]
lemma contractL_mapL : ∀ cs : List (E × WT E),
    contractL R' (mapL g cs) = mapL g (contractL (fun e => R' (g e)) cs)
  | [] => by simp
  | (e, d) :: cs => by
      simp only [mapL_cons]
      rw [contractL_cons, contractL_cons, contract_map d, contractL_mapL cs]
      by_cases h : R' (g e)
      · rw [if_pos h, if_pos h, mapL_cons]
      · rw [if_neg h, if_neg h, mapL_append, kids_map]
end

end Rename

/-- `R` on the original edges; the pendant edge `none` is outside. -/
def Rs (R : E → Prop) : Option E → Prop
  | none => False
  | Option.some e => R e

@[simp] lemma Rs_none (R : E → Prop) : Rs R none ↔ False := Iff.rfl
@[simp] lemma Rs_some (R : E → Prop) (e : E) : Rs R (some e) ↔ R e := Iff.rfl

instance instDecRs (R : E → Prop) [DecidablePred R] : DecidablePred (Rs R)
  | none => isFalse id
  | Option.some e => inferInstanceAs (Decidable (R e))


section Local

variable (R : E → Prop) [DecidablePred R]

lemma contract_some (d : WT E) : contract (Rs R) (map some d) = map some (contract R d) := by
  rw [contract_map]; congr 1

lemma contractL_some (cs : List (E × WT E)) :
    contractL (Rs R) (mapL some cs) = mapL some (contractL R cs) := by
  rw [contractL_mapL]; congr 1

lemma not_Rs_none : ¬ Rs R (none : Option E) := id

lemma contract_pend_leaf (ks : List (E × WT E)) :
    contract (Rs R) (node ((none, node []) :: mapL some ks)) = map some (contract R (node ks)) := by
  rw [contract_node, contractL_cons, if_neg (not_Rs_none R), contractL_some]
  simp

mutual
/-- Contracting away the pendant edge (and the edges outside `R`). -/
lemma contract_pendT (a : E) : ∀ d : WT E, contract (Rs R) (pendT a d) = map some (contract R d)
  | node cs => by simp only [pendT_node, contract_node, map_node]; rw [contractL_pendL a cs]
lemma contractL_pendL (a : E) : ∀ cs : List (E × WT E),
    contractL (Rs R) (pendL a cs) = mapL some (contractL R cs)
  | [] => by simp
  | (e, d) :: cs => by
      rw [pendL_cons, contractL_cons, contractL_cons, contractL_pendL a cs]
      have hX : contract (Rs R) (if e = a then node ((none, node []) :: mapL some d.kids)
          else pendT a d) = map some (contract R d) := by
        split_ifs
        · rw [contract_pend_leaf, node_kids]
        · exact contract_pendT a d
      rw [hX]
      by_cases h : R e
      · rw [if_pos (show Rs R (some e) from h), if_pos h, mapL_cons]
      · rw [if_neg (show ¬ Rs R (some e) from h), if_neg h, mapL_append, kids_map]
end

lemma contract_pendO (o : Option E) (T : WT E) :
    contract (Rs R) (pendO o T) = map some (contract R T) := by
  obtain ⟨ks⟩ := T
  cases o with
  | none => exact contract_pend_leaf R ks
  | some a =>
    simp only [pendO, pendA, kids_node, contract_node, map_node]
    rw [contractL_pendL]

mutual
lemma none_mem_pendT (a : E) : ∀ d : WT E, a ∈ edges d → (none : Option E) ∈ edges (pendT a d)
  | node cs, h => by
      simp only [pendT_node, edges_node] at h ⊢; exact none_mem_pendL a cs h
lemma none_mem_pendL (a : E) : ∀ cs : List (E × WT E), a ∈ edgesL cs →
    (none : Option E) ∈ edgesL (pendL a cs)
  | [], h => by simp at h
  | (e, d) :: cs, h => by
      rw [pendL_cons, edgesL_cons]
      by_cases hea : e = a
      · rw [if_pos hea]; simp
      · rw [if_neg hea]
        replace h : a = e ∨ a ∈ edges d ∨ a ∈ edgesL cs := by simpa [or_assoc] using h
        rcases h with h | h | h
        · exact absurd h.symm hea
        · simp [none_mem_pendT a d h]
        · simp [none_mem_pendL a cs h]
end

lemma none_not_mem_map (d : WT E) : (none : Option E) ∉ edges (map some d) := by
  rw [edges_map]; simp

mutual
/-- The node where the pendant edge hangs, in the contraction. -/
lemma clus_pendT (a : E) : ∀ d : WT E, a ∈ edges d →
    clus (Rs R) none (pendT a d) = (if R a then some a else clus R a d).map some
  | node cs, h => by
      simp only [pendT_node, clus_node, edges_node] at h ⊢; exact clusL_pendL a cs h
lemma clusL_pendL (a : E) : ∀ cs : List (E × WT E), a ∈ edgesL cs →
    clusL (Rs R) none (pendL a cs) = (if R a then some a else clusL R a cs).map some
  | [], h => by simp at h
  | (e, d) :: cs, h => by
      rw [pendL_cons, clusL_cons, clusL_cons, if_neg (Option.some_ne_none e)]
      by_cases hea : e = a
      · subst hea
        rw [if_pos rfl, if_pos rfl, if_pos (by simp)]
        simp only [clus_node, clusL_cons]
        by_cases hR : R e
        · rw [if_pos (show Rs R (some e) from hR), if_pos hR]; rfl
        · rw [if_neg (show ¬ Rs R (some e) from hR), if_neg hR]; rfl
      · rw [if_neg hea, if_neg hea]
        by_cases had : a ∈ edges d
        · rw [if_pos (none_mem_pendT a d had), if_pos had, clus_pendT a d had]
          by_cases hRa : R a
          · rw [if_pos hRa, if_pos hRa]; rfl
          · rw [if_neg hRa, if_neg hRa]
            cases clus R a d with
            | none =>
              by_cases hRe : R e
              · rw [if_pos (show Rs R (some e) from hRe), if_pos hRe]; rfl
              · rw [if_neg (show ¬ Rs R (some e) from hRe), if_neg hRe]; rfl
            | some x => rfl
        · have hcs : a ∈ edgesL cs := by
            replace h : a = e ∨ a ∈ edges d ∨ a ∈ edgesL cs := by simpa [or_assoc] using h
            rcases h with h | h | h
            · exact absurd h.symm hea
            · exact absurd h had
            · exact h
          rw [pendT_eq_map a d had, if_neg (none_not_mem_map d), if_neg had,
            clusL_pendL a cs hcs]
end

lemma clus_pendO (o : Option E) (T : WT E) (ho : ∀ a, o = Option.some a → a ∈ edges T) :
    clus (Rs R) none (pendO o T) = (clusK R T o).map some := by
  obtain ⟨ks⟩ := T
  cases o with
  | none => simp [pendO, pendA, clusK, clusL_cons]
  | some a =>
    simp only [pendO, pendA, kids_node, clus_node, clusK, clusW]
    rw [clusL_pendL R a ks (by simpa using ho a rfl)]

mutual
lemma edges_pendT_perm (a : E) : ∀ d : WT E, (edges d).Nodup → a ∈ edges d →
    (edges (pendT a d)).Perm (none :: (edges d).map some)
  | node cs, h1, h2 => by
      simp only [pendT_node, edges_node] at h1 h2 ⊢; exact edgesL_pendL_perm a cs h1 h2
lemma edgesL_pendL_perm (a : E) : ∀ cs : List (E × WT E), (edgesL cs).Nodup → a ∈ edgesL cs →
    (edgesL (pendL a cs)).Perm (none :: (edgesL cs).map some)
  | [], _, h => by simp at h
  | (e, d) :: cs, hnd, h => by
      obtain ⟨hed, hecs, hndd, hndcs, hdcs⟩ := nodup_cons_iff.mp hnd
      rw [pendL_cons, edgesL_cons, edgesL_cons]
      by_cases hea : e = a
      · subst hea
        rw [if_pos rfl, pendL_eq_mapL e cs hecs, edgesL_mapL]
        simp only [edges_node, edgesL_cons, edgesL_mapL, edgesL_kids, edges_node, List.map_cons,
          List.map_append, List.cons_append, List.nil_append]
        rw [show edgesL ([] : List (Option E × WT (Option E))) = [] from rfl, List.nil_append]
        exact List.Perm.swap _ _ _
      · rw [if_neg hea]
        replace h : a = e ∨ a ∈ edges d ∨ a ∈ edgesL cs := by simpa [or_assoc] using h
        rcases h with h | h | h
        · exact absurd h.symm hea
        · rw [pendL_eq_mapL a cs (fun h' => hdcs a h h'), edgesL_mapL]
          simp only [List.map_append, List.map_cons, List.cons_append]
          refine List.Perm.trans (List.Perm.cons _ (List.Perm.append_right _
            (edges_pendT_perm a d hndd h))) ?_
          rw [List.cons_append]
          exact List.Perm.swap _ _ _
        · rw [pendT_eq_map a d (fun h' => hdcs a h' h), edges_map]
          simp only [List.map_append, List.map_cons, List.cons_append]
          refine List.Perm.trans (List.Perm.cons _ (List.Perm.append_left _
            (edgesL_pendL_perm a cs hndcs h))) ?_
          refine List.Perm.trans (List.Perm.cons _ List.perm_middle) ?_
          exact List.Perm.swap _ _ _
end

lemma nodup_pendO (o : Option E) (T : WT E) (hnd : (edges T).Nodup)
    (ho : ∀ a, o = Option.some a → a ∈ edges T) : (edges (pendO o T)).Nodup := by
  have hp : (edges (pendO o T)).Perm (none :: (edges T).map some) := by
    obtain ⟨ks⟩ := T
    cases o with
    | none => simp [pendO, pendA, edgesL_mapL]
    | some a =>
      simpa [pendO, pendA] using edgesL_pendL_perm a ks (by simpa using hnd) (by simpa using ho a rfl)
  rw [hp.nodup_iff, List.nodup_cons]
  exact ⟨by simp, hnd.map (Option.some_injective _)⟩

mutual
lemma none_leaf_pendT (a : E) : ∀ d : WT E, a ∈ edges d → (none : Option E) ∈ leaves (pendT a d)
  | node cs, h => by
      simp only [pendT_node, edges_node, leaves_node] at h ⊢; exact none_leaf_pendL a cs h
lemma none_leaf_pendL (a : E) : ∀ cs : List (E × WT E), a ∈ edgesL cs →
    (none : Option E) ∈ leavesL (pendL a cs)
  | [], h => by simp at h
  | (e, d) :: cs, h => by
      rw [pendL_cons, mem_leavesL_cons]
      by_cases hea : e = a
      · rw [if_pos hea]
        right; left
        refine ⟨by simp, ?_⟩
        rw [leaves_node, mem_leavesL_cons]
        left; exact ⟨rfl, rfl⟩
      · rw [if_neg hea]
        replace h : a = e ∨ a ∈ edges d ∨ a ∈ edgesL cs := by simpa [or_assoc] using h
        rcases h with h | h | h
        · exact absurd h.symm hea
        · right; left
          refine ⟨?_, none_leaf_pendT a d h⟩
          intro hk
          have := none_leaf_pendT a d h
          rw [← leavesL_kids, hk] at this
          simp at this
        · right; right; exact none_leaf_pendL a cs h
end

lemma none_leaf_pendO (o : Option E) (T : WT E) (ho : ∀ a, o = Option.some a → a ∈ edges T) :
    (none : Option E) ∈ leaves (pendO o T) := by
  obtain ⟨ks⟩ := T
  cases o with
  | none => simp [pendO, pendA, leaves_node, mem_leavesL_cons]
  | some a =>
    simp only [pendO, pendA, kids_node, leaves_node]
    exact none_leaf_pendL a ks (by simpa using ho a rfl)

variable {A : Type*} [CommRing A]

/-- **The pendant edge in a contraction.** -/
theorem V900_pendO_local (f : E → A) (o : Option E) (T : WT E) (hnd : (edges T).Nodup)
    (ho : ∀ a, o = Option.some a → a ∈ edges T) :
    V900 (labO f (-1)) (contract (fun x => Rs R x ∨ x = none) (pendO o T)) =
      V900 (labO f (-1)) (pendO (clusK R T o) (contract R T)) := by
  have h := V900_leaf_local (Rs R) none (labO f (-1)) (-1) (pendO o T) (nodup_pendO o T hnd ho)
    (none_leaf_pendO o T ho)
  have hf : (fun x : Option E => if x = none then (if Rs R none then labO f (-1) none + -1 else -1)
      else labO f (-1) x) = labO f (-1) := by
    funext x; cases x with
    | none => rw [if_pos rfl, if_neg (not_Rs_none R)]; rfl
    | some e => rw [if_neg (Option.some_ne_none e)]
  rw [hf] at h
  rw [h, clusW, if_neg (not_Rs_none R), clus_pendO R o T ho, contract_pendO,
    pendO_map some (clusK R T o) (contract R T) (fun _ _ _ _ h => Option.some_injective _ h),
    V900_mapE]
  congr 1
  funext x; cases x <;> rfl

/-- **Killing the variables outside `R` in a leaf term.** -/
theorem kill_phiR (o : Option E) (T : WT E) (hnd : (edges T).Nodup)
    (ho : ∀ a, o = Option.some a → a ∈ edges T) :
    kill R (phiR (X : E → MvPolynomial E ℚ) T o) = phiR X (contract R T) (clusK R T o) := by
  rw [phiR_map]
  simp only [kill_X]
  unfold phiR
  rw [npts_contract, V900_contract, ← V900_pendO_local R X o T hnd ho,
    ← V900_contract (R := fun x => Rs R x ∨ x = none) (W := pendO o T)]
  congr 2
  funext x; cases x with
  | none => simp [labO, not_Rs_none]
  | some e => by_cases h : R e <;> simp [labO, Rs, h]

/-- **Locality of the leaf terms.** -/
theorem coeff_phiR_local (o : Option E) (T : WT E) (hnd : (edges T).Nodup)
    (ho : ∀ a, o = Option.some a → a ∈ edges T) (m : E →₀ ℕ) (hm : ∀ e ∈ m.support, R e) :
    (phiR (X : E → MvPolynomial E ℚ) T o).coeff m =
      (phiR X (contract R T) (clusK R T o)).coeff m := by
  rw [← coeff_kill m hm, kill_phiR R o T hnd ho]

end Local

end Transmission
