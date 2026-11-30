/-
  Structural identities of the moment recursion (variance proof v2, Lemma 2.1(b)):
  * contraction: giving the edges outside `R` length `0` is the same as contracting them;
  * the moments do not depend on the order of the children;
  * naturality: the recursion commutes with ring homomorphisms (so the variance of the tree
    with lengths `x` is the evaluation at `x` of the polynomial with lengths `X_e`).
-/
import Transmission.Variance.Skel.Moments

namespace Transmission
namespace WT

variable {E : Type*} {A : Type*} [CommRing A]

/-! ## Contraction -/

section Contract

variable (R : E → Prop) [DecidablePred R]

@[simp] lemma contract_node (cs : List (E × WT E)) :
    contract R (node cs) = node (contractL R cs) := by simp [contract]

@[simp] lemma contractL_nil : contractL R ([] : List (E × WT E)) = [] := by simp [contractL]

lemma contractL_cons (e : E) (d : WT E) (cs : List (E × WT E)) :
    contractL R ((e, d) :: cs) =
      if R e then (e, contract R d) :: contractL R cs else (contract R d).kids ++ contractL R cs := by
  simp [contractL]

variable {R}

mutual
lemma bsum_contract (f : E → A) :
    ∀ d : WT E, bsum (fun e => if R e then f e else 0) d = bsum f (contract R d)
  | node cs => by simp only [bsum_node, contract_node]; exact bsumL_contract f cs
lemma bsumL_contract (f : E → A) :
    ∀ cs : List (E × WT E),
      bsumL (fun e => if R e then f e else 0) cs = bsumL f (contractL R cs)
  | [] => by simp
  | (e, d) :: cs => by
      rw [bsumL_cons, contractL_cons, bsum_contract f d, bsumL_contract f cs]
      by_cases h : R e
      · simp [h]
      · simp only [h, ite_false, cB_zero, bsumL_append]
        rw [← bsum_eq_kids]
end

mutual
lemma m1_contract (f : E → A) (n : A) :
    ∀ d : WT E, m1 (fun e => if R e then f e else 0) n d = m1 f n (contract R d)
  | node cs => by simp only [m1_node, contract_node]; exact m1L_contract f n cs
lemma m1L_contract (f : E → A) (n : A) :
    ∀ cs : List (E × WT E),
      m1L (fun e => if R e then f e else 0) n cs = m1L f n (contractL R cs)
  | [] => by simp
  | (e, d) :: cs => by
      rw [m1L_cons, contractL_cons, bsum_contract f d, m1_contract f n d, m1L_contract f n cs]
      by_cases h : R e
      · simp [h]
      · simp only [h, ite_false, c1_zero, m1L_append]
        rw [← m1_eq_kids]
end

mutual
lemma m2_contract (f : E → A) (n : A) :
    ∀ d : WT E, m2 (fun e => if R e then f e else 0) n d = m2 f n (contract R d)
  | node cs => by simp only [m2_node, contract_node]; exact m2L_contract f n cs
lemma m2L_contract (f : E → A) (n : A) :
    ∀ cs : List (E × WT E),
      m2L (fun e => if R e then f e else 0) n cs = m2L f n (contractL R cs)
  | [] => by simp
  | (e, d) :: cs => by
      rw [m2L_cons, contractL_cons, bsum_contract f d, m1_contract f n d, m2_contract f n d,
        m2L_contract f n cs]
      by_cases h : R e
      · simp [h]
      · simp only [h, ite_false, c2_zero, m2L_append]
        rw [← m2_eq_kids]
end

lemma npts_contract (f : E → A) (W : WT E) :
    npts (fun e => if R e then f e else 0) W = npts f (contract R W) := by
  simp only [npts, bsum_contract]

/-- **Contraction.** Lengths `0` outside `R` = contracting the edges outside `R`. -/
theorem V900_contract (f : E → A) (W : WT E) :
    V900 (fun e => if R e then f e else 0) W = V900 f (contract R W) := by
  simp only [V900, npts_contract, m1_contract, m2_contract]

end Contract

/-! ## Order of the children -/

lemma bsumL_perm (f : E → A) {cs ds : List (E × WT E)} (h : cs.Perm ds) :
    bsumL f cs = bsumL f ds := by
  induction h with
  | nil => rfl
  | cons p _ ih => obtain ⟨e, d⟩ := p; simp [ih]
  | swap p q _ => obtain ⟨e, d⟩ := p; obtain ⟨e', d'⟩ := q; simp; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma m1L_perm (f : E → A) (n : A) {cs ds : List (E × WT E)} (h : cs.Perm ds) :
    m1L f n cs = m1L f n ds := by
  induction h with
  | nil => rfl
  | cons p _ ih => obtain ⟨e, d⟩ := p; simp [ih]
  | swap p q _ => obtain ⟨e, d⟩ := p; obtain ⟨e', d'⟩ := q; simp; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma m2L_perm (f : E → A) (n : A) {cs ds : List (E × WT E)} (h : cs.Perm ds) :
    m2L f n cs = m2L f n ds := by
  induction h with
  | nil => rfl
  | cons p _ ih => obtain ⟨e, d⟩ := p; simp [ih]
  | swap p q _ => obtain ⟨e, d⟩ := p; obtain ⟨e', d'⟩ := q; simp; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Naturality -/

section Nat

variable {B : Type*} [CommRing B] (φ : A →+* B)

lemma cB_map (l b : A) : φ (cB l b) = cB (φ l) (φ b) := by simp [cB]
lemma c1_map (n l b t1 : A) : φ (c1 n l b t1) = c1 (φ n) (φ l) (φ b) (φ t1) := by
  simp [c1, map_ofNat]
lemma c2_map (n l b t1 t2 : A) :
    φ (c2 n l b t1 t2) = c2 (φ n) (φ l) (φ b) (φ t1) (φ t2) := by
  simp [c2, map_ofNat]

mutual
lemma bsum_map (f : E → A) : ∀ d : WT E, bsum (fun e => φ (f e)) d = φ (bsum f d)
  | node cs => by simp only [bsum_node]; exact bsumL_map f cs
lemma bsumL_map (f : E → A) :
    ∀ cs : List (E × WT E), bsumL (fun e => φ (f e)) cs = φ (bsumL f cs)
  | [] => by simp
  | (e, d) :: cs => by
      rw [bsumL_cons, bsumL_cons, map_add, cB_map, bsum_map f d, bsumL_map f cs]
end

mutual
lemma m1_map (f : E → A) (n : A) : ∀ d : WT E, m1 (fun e => φ (f e)) (φ n) d = φ (m1 f n d)
  | node cs => by simp only [m1_node]; exact m1L_map f n cs
lemma m1L_map (f : E → A) (n : A) :
    ∀ cs : List (E × WT E), m1L (fun e => φ (f e)) (φ n) cs = φ (m1L f n cs)
  | [] => by simp
  | (e, d) :: cs => by
      rw [m1L_cons, m1L_cons, map_add, c1_map, bsum_map φ f d, m1_map f n d, m1L_map f n cs]
end

mutual
lemma m2_map (f : E → A) (n : A) : ∀ d : WT E, m2 (fun e => φ (f e)) (φ n) d = φ (m2 f n d)
  | node cs => by simp only [m2_node]; exact m2L_map f n cs
lemma m2L_map (f : E → A) (n : A) :
    ∀ cs : List (E × WT E), m2L (fun e => φ (f e)) (φ n) cs = φ (m2L f n cs)
  | [] => by simp
  | (e, d) :: cs => by
      rw [m2L_cons, m2L_cons, map_add, c2_map, bsum_map φ f d, m1_map φ f n d, m2_map f n d,
        m2L_map f n cs]
end

lemma npts_map (f : E → A) (W : WT E) : npts (fun e => φ (f e)) W = φ (npts f W) := by
  simp [npts, bsum_map]

/-- **Naturality** of `900 V` under ring homomorphisms. -/
theorem V900_map (f : E → A) (W : WT E) : V900 (fun e => φ (f e)) W = φ (V900 f W) := by
  simp only [V900, npts_map, m1_map, m2_map]
  simp [map_ofNat]

end Nat

end WT
end Transmission
