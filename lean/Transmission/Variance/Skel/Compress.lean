/-
  Compressing chains (variance proof v2, §2 "骨架"): a non-root node with exactly one child is
  merged into the edge above it.  Edges of the compressed tree are the chains `List E` of the
  original edges; their length is the sum of the original lengths.
-/
import Transmission.Variance.Skel.Contract

namespace Transmission
namespace WT

variable {E : Type*}

mutual
/-- Compress all chains below the root (the root itself is kept). -/
def compress : WT E → WT (List E)
  | node cs => node (compressL cs)
/-- Forest version. -/
def compressL : List (E × WT E) → List (List E × WT (List E))
  | [] => []
  | (e, d) :: cs => compressE e d :: compressL cs
/-- The chain starting with the edge `e` above `d`. -/
def compressE (e : E) : WT E → List E × WT (List E)
  | node [] => ([e], node [])
  | node [(e', d')] => (e :: (compressE e' d').1, (compressE e' d').2)
  | node (p :: q :: cs) => ([e], node (compressL (p :: q :: cs)))
end

@[simp] lemma compress_node (cs : List (E × WT E)) : compress (node cs) = node (compressL cs) := by
  simp [compress]

@[simp] lemma compressL_nil : compressL ([] : List (E × WT E)) = [] := by simp [compressL]

@[simp] lemma compressL_cons (e : E) (d : WT E) (cs : List (E × WT E)) :
    compressL ((e, d) :: cs) = compressE e d :: compressL cs := by simp [compressL]

@[simp] lemma compressE_nil (e : E) : compressE e (node []) = ([e], node []) := by
  simp [compressE]

@[simp] lemma compressE_one (e e' : E) (d' : WT E) :
    compressE e (node [(e', d')]) = (e :: (compressE e' d').1, (compressE e' d').2) := by
  simp [compressE]

@[simp] lemma compressE_two (e : E) (p q : E × WT E) (cs : List (E × WT E)) :
    compressE e (node (p :: q :: cs)) = ([e], node (compressL (p :: q :: cs))) := by
  simp [compressE]

variable {A : Type*} [CommRing A]

/-- Length of a chain. -/
def csum (f : E → A) (l : List E) : A := (l.map f).sum

@[simp] lemma csum_cons (f : E → A) (e : E) (l : List E) : csum f (e :: l) = f e + csum f l := by
  simp [csum]

@[simp] lemma csum_nil (f : E → A) : csum f [] = 0 := by simp [csum]

lemma csum_single (f : E → A) (e : E) : csum f [e] = f e := by simp [csum]

lemma bsumL_cons' (f : E → A) (p : E × WT E) (cs : List (E × WT E)) :
    bsumL f (p :: cs) = cB (f p.1) (bsum f p.2) + bsumL f cs := by
  obtain ⟨e, d⟩ := p; simp

lemma m1L_cons' (f : E → A) (n : A) (p : E × WT E) (cs : List (E × WT E)) :
    m1L f n (p :: cs) = c1 n (f p.1) (bsum f p.2) (m1 f n p.2) + m1L f n cs := by
  obtain ⟨e, d⟩ := p; simp

lemma m2L_cons' (f : E → A) (n : A) (p : E × WT E) (cs : List (E × WT E)) :
    m2L f n (p :: cs) = c2 n (f p.1) (bsum f p.2) (m1 f n p.2) (m2 f n p.2) + m2L f n cs := by
  obtain ⟨e, d⟩ := p; simp

/-! Moments are preserved: one mutual induction for the three quantities, stated for a fixed
`n` (the number of points is preserved too, so `n` can be chosen afterwards). -/

mutual
lemma bsum_compress (f : E → A) : ∀ d : WT E, bsum (csum f) (compress d) = bsum f d
  | node cs => by simp only [compress_node, bsum_node]; exact bsumL_compress f cs
lemma bsumL_compress (f : E → A) :
    ∀ cs : List (E × WT E), bsumL (csum f) (compressL cs) = bsumL f cs
  | [] => by simp
  | (e, d) :: cs => by
      rw [compressL_cons, bsumL_cons', bsumL_compress f cs, bsum_compressE f e d, bsumL_cons]
lemma bsum_compressE (f : E → A) (e : E) :
    ∀ d : WT E,
      cB (csum f (compressE e d).1) (bsum (csum f) (compressE e d).2) = cB (f e) (bsum f d)
  | node [] => by simp
  | node [(e', d')] => by
      rw [compressE_one, csum_cons, bsum_node, bsumL_cons, bsumL_nil]
      have := bsum_compressE f e' d'
      rw [← this, cB_comp]
  | node (p :: q :: cs) => by
      rw [compressE_two, csum_single, bsum_node, bsum_node, bsumL_compress f (p :: q :: cs)]
end

mutual
lemma m1_compress (f : E → A) (n : A) : ∀ d : WT E, m1 (csum f) n (compress d) = m1 f n d
  | node cs => by simp only [compress_node, m1_node]; exact m1L_compress f n cs
lemma m1L_compress (f : E → A) (n : A) :
    ∀ cs : List (E × WT E), m1L (csum f) n (compressL cs) = m1L f n cs
  | [] => by simp
  | (e, d) :: cs => by
      rw [compressL_cons, m1L_cons', m1L_compress f n cs, m1_compressE f n e d, m1L_cons]
lemma m1_compressE (f : E → A) (n : A) (e : E) :
    ∀ d : WT E,
      c1 n (csum f (compressE e d).1) (bsum (csum f) (compressE e d).2)
          (m1 (csum f) n (compressE e d).2) = c1 n (f e) (bsum f d) (m1 f n d)
  | node [] => by simp
  | node [(e', d')] => by
      rw [compressE_one, csum_cons, bsum_node, bsumL_cons, bsumL_nil, m1_node, m1L_cons, m1L_nil]
      have h1 := bsum_compressE f e' d'
      have h2 := m1_compressE f n e' d'
      rw [← h1, ← h2]
      simp only [cB, add_zero]
      rw [← c1_comp n (f e) (csum f (compressE e' d').1)]
      simp only [cB, add_zero]
  | node (p :: q :: cs) => by
      rw [compressE_two, csum_single, bsum_node, bsum_node, bsumL_compress f (p :: q :: cs),
        m1_node, m1_node, m1L_compress f n (p :: q :: cs)]
end

mutual
lemma m2_compress (f : E → A) (n : A) : ∀ d : WT E, m2 (csum f) n (compress d) = m2 f n d
  | node cs => by simp only [compress_node, m2_node]; exact m2L_compress f n cs
lemma m2L_compress (f : E → A) (n : A) :
    ∀ cs : List (E × WT E), m2L (csum f) n (compressL cs) = m2L f n cs
  | [] => by simp
  | (e, d) :: cs => by
      rw [compressL_cons, m2L_cons', m2L_compress f n cs, m2_compressE f n e d, m2L_cons]
lemma m2_compressE (f : E → A) (n : A) (e : E) :
    ∀ d : WT E,
      c2 n (csum f (compressE e d).1) (bsum (csum f) (compressE e d).2)
          (m1 (csum f) n (compressE e d).2) (m2 (csum f) n (compressE e d).2) =
        c2 n (f e) (bsum f d) (m1 f n d) (m2 f n d)
  | node [] => by simp
  | node [(e', d')] => by
      rw [compressE_one, csum_cons, bsum_node, bsumL_cons, bsumL_nil, m1_node, m1L_cons, m1L_nil,
        m2_node, m2L_cons, m2L_nil]
      have h1 := bsum_compressE f e' d'
      have h2 := m1_compressE f n e' d'
      have h3 := m2_compressE f n e' d'
      rw [← h1, ← h2, ← h3]
      simp only [cB, add_zero]
      rw [← c2_comp n (f e) (csum f (compressE e' d').1)]
      simp only [cB, c1, add_zero]
  | node (p :: q :: cs) => by
      rw [compressE_two, csum_single, bsum_node, bsum_node, bsumL_compress f (p :: q :: cs),
        m1_node, m1_node, m1L_compress f n (p :: q :: cs),
        m2_node, m2_node, m2L_compress f n (p :: q :: cs)]
end

lemma npts_compress (f : E → A) (W : WT E) : npts (csum f) (compress W) = npts f W := by
  simp [npts, bsum_compress]

/-- **Compression** preserves `900 V`. -/
theorem V900_compress (f : E → A) (W : WT E) : V900 (csum f) (compress W) = V900 f W := by
  simp only [V900, npts_compress, m1_compress, m2_compress]

end WT
end Transmission
