/-
  Skeleton trees with edge lengths and the variance as a polynomial in the lengths
  (variance proof v2, §2).

  A rooted tree is `WT E`: a node is the list of its child edges, each edge carries an
  identifier `e : E` and leads to a subtree.  Edge lengths are a function `f : E → A` into an
  arbitrary commutative ring.  For natural lengths the tree stands for its subdivision: an edge
  of length `ℓ` carries the points at positions `1, …, ℓ` (position `ℓ` is the child node), and an
  edge of length `0` merges the child node into its parent.

  For the points strictly below a node, with `ψ` the transmission measured from the node
  (`ψ(P) = Σ_{unit edges ε on the path} (n − 2 · #below ε)`), we track
    `bsum` = number of points,  `m1 = 6 Σ ψ`,  `m2 = 30 Σ ψ²`
  (scaled so that no division occurs).  Along an edge of length `ℓ` above a subtree with `B`
  points, the position `t` has `ψ(t) = a t + t²` with `a = n − 2ℓ − 2B − 1`, and the Faulhaber
  sums give the recursion below.  Finally `V900 = 30 n m2 − 25 m1² = 900 V`.
-/
import Mathlib
import CheckerCore.WT

namespace Transmission

namespace WT

variable {E : Type*}

@[simp] lemma kids_node (cs : List (E × WT E)) : (node cs).kids = cs := rfl

@[simp] lemma node_kids (d : WT E) : node d.kids = d := by cases d; rfl

variable {A : Type*} [CommRing A]

/-! ## The recursion -/

/-- Contribution of one edge of length `l` above a subtree with `B` points and moments
`t1, t2`, to the number of points. -/
def cB (l B : A) : A := l + B

/-- Contribution to `m1 = 6 Σ ψ`. -/
def c1 (n l B t1 : A) : A :=
  3 * (n - 2 * l - 2 * B - 1) * (l * (l + 1)) + l * (l + 1) * (2 * l + 1) +
    6 * B * ((n - 2 * l - 2 * B - 1) * l + l ^ 2) + t1

/-- Contribution to `m2 = 30 Σ ψ²`. -/
def c2 (n l B t1 t2 : A) : A :=
  5 * (n - 2 * l - 2 * B - 1) ^ 2 * (l * (l + 1) * (2 * l + 1)) +
    15 * (n - 2 * l - 2 * B - 1) * (l * (l + 1)) ^ 2 +
    l * (l + 1) * (2 * l + 1) * (3 * l ^ 2 + 3 * l - 1) +
    30 * B * ((n - 2 * l - 2 * B - 1) * l + l ^ 2) ^ 2 +
    10 * ((n - 2 * l - 2 * B - 1) * l + l ^ 2) * t1 + t2

mutual
/-- Number of points strictly below the root. -/
def bsum (f : E → A) : WT E → A
  | node cs => bsumL f cs
/-- Forest version. -/
def bsumL (f : E → A) : List (E × WT E) → A
  | [] => 0
  | (e, d) :: cs => cB (f e) (bsum f d) + bsumL f cs
end

mutual
/-- `6 Σ ψ` over the points strictly below the root. -/
def m1 (f : E → A) (n : A) : WT E → A
  | node cs => m1L f n cs
/-- Forest version. -/
def m1L (f : E → A) (n : A) : List (E × WT E) → A
  | [] => 0
  | (e, d) :: cs => c1 n (f e) (bsum f d) (m1 f n d) + m1L f n cs
end

mutual
/-- `30 Σ ψ²` over the points strictly below the root. -/
def m2 (f : E → A) (n : A) : WT E → A
  | node cs => m2L f n cs
/-- Forest version. -/
def m2L (f : E → A) (n : A) : List (E × WT E) → A
  | [] => 0
  | (e, d) :: cs => c2 n (f e) (bsum f d) (m1 f n d) (m2 f n d) + m2L f n cs
end

/-- Number of points `n = 1 + bsum`. -/
def npts (f : E → A) (W : WT E) : A := 1 + bsum f W

/-- `900 · V`, `V = n Σ σ² − (Σ σ)²`. -/
def V900 (f : E → A) (W : WT E) : A :=
  30 * npts f W * m2 f (npts f W) W - 25 * m1 f (npts f W) W ^ 2

@[simp] lemma bsum_node (f : E → A) (cs) : bsum f (node cs) = bsumL f cs := by simp [bsum]
@[simp] lemma bsumL_nil (f : E → A) : bsumL f ([] : List (E × WT E)) = 0 := by simp [bsumL]
@[simp] lemma bsumL_cons (f : E → A) (e : E) (d : WT E) (cs) :
    bsumL f ((e, d) :: cs) = cB (f e) (bsum f d) + bsumL f cs := by simp [bsumL]
@[simp] lemma m1_node (f : E → A) (n : A) (cs) : m1 f n (node cs) = m1L f n cs := by simp [m1]
@[simp] lemma m1L_nil (f : E → A) (n : A) : m1L f n ([] : List (E × WT E)) = 0 := by simp [m1L]
@[simp] lemma m1L_cons (f : E → A) (n : A) (e : E) (d : WT E) (cs) :
    m1L f n ((e, d) :: cs) = c1 n (f e) (bsum f d) (m1 f n d) + m1L f n cs := by simp [m1L]
@[simp] lemma m2_node (f : E → A) (n : A) (cs) : m2 f n (node cs) = m2L f n cs := by simp [m2]
@[simp] lemma m2L_nil (f : E → A) (n : A) : m2L f n ([] : List (E × WT E)) = 0 := by simp [m2L]
@[simp] lemma m2L_cons (f : E → A) (n : A) (e : E) (d : WT E) (cs) :
    m2L f n ((e, d) :: cs) = c2 n (f e) (bsum f d) (m1 f n d) (m2 f n d) + m2L f n cs := by
  simp [m2L]

lemma bsum_eq_kids (f : E → A) (d : WT E) : bsum f d = bsumL f d.kids := by cases d; simp
lemma m1_eq_kids (f : E → A) (n : A) (d : WT E) : m1 f n d = m1L f n d.kids := by cases d; simp
lemma m2_eq_kids (f : E → A) (n : A) (d : WT E) : m2 f n d = m2L f n d.kids := by cases d; simp

@[simp] lemma bsumL_append (f : E → A) (cs ds : List (E × WT E)) :
    bsumL f (cs ++ ds) = bsumL f cs + bsumL f ds := by
  induction cs with
  | nil => simp
  | cons p cs ih => obtain ⟨e, d⟩ := p; simp [ih]; ring

@[simp] lemma m1L_append (f : E → A) (n : A) (cs ds : List (E × WT E)) :
    m1L f n (cs ++ ds) = m1L f n cs + m1L f n ds := by
  induction cs with
  | nil => simp
  | cons p cs ih => obtain ⟨e, d⟩ := p; simp [ih]; ring

@[simp] lemma m2L_append (f : E → A) (n : A) (cs ds : List (E × WT E)) :
    m2L f n (cs ++ ds) = m2L f n cs + m2L f n ds := by
  induction cs with
  | nil => simp
  | cons p cs ih => obtain ⟨e, d⟩ := p; simp [ih]; ring

/-! ## Local identities of the recursion -/

/-- An edge of length `0` contributes exactly its subtree (the child node merges into the
parent). -/
lemma cB_zero (B : A) : cB 0 B = B := by simp [cB]
lemma c1_zero (n B t1 : A) : c1 n 0 B t1 = t1 := by simp [c1]
lemma c2_zero (n B t1 t2 : A) : c2 n 0 B t1 t2 = t2 := by simp [c2]

/-- Two edges in a row through a node with a single child: lengths add. -/
lemma cB_comp (l₁ l₂ B : A) : cB l₁ (cB l₂ B + 0) = cB (l₁ + l₂) B := by simp [cB]; ring

lemma c1_comp (n l₁ l₂ B t1 : A) :
    c1 n l₁ (cB l₂ B + 0) (c1 n l₂ B t1 + 0) = c1 n (l₁ + l₂) B t1 := by
  simp only [c1, cB, add_zero]; ring

lemma c2_comp (n l₁ l₂ B t1 t2 : A) :
    c2 n l₁ (cB l₂ B + 0) (c1 n l₂ B t1 + 0) (c2 n l₂ B t1 t2 + 0) = c2 n (l₁ + l₂) B t1 t2 := by
  simp only [c2, c1, cB, add_zero]; ring

end WT

end Transmission
