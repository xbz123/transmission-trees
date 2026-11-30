/-
  Rooted trees with edge identifiers, edges and contraction (no Mathlib, so that the finite
  checks can be precompiled).  The lemmas are in `Transmission/Variance/Skel/`.
-/
universe u

namespace Transmission

/-- A rooted tree whose edges carry identifiers in `E`. -/
inductive WT (E : Type u) where
  | node : List (E × WT E) → WT E

namespace WT

variable {E : Type u}

section DecEq

variable [DecidableEq E]

mutual
/-- Decidable equality of trees. -/
def decEqWT : (a b : WT E) → Decidable (a = b)
  | node xs, node ys =>
    match decEqL xs ys with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun h' => h (WT.node.inj h'))
/-- Forest version. -/
def decEqL : (xs ys : List (E × WT E)) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h => nomatch h)
  | _ :: _, [] => isFalse (fun h => nomatch h)
  | (e, d) :: xs, (f, g) :: ys =>
    if he : e = f then
      match decEqWT d g with
      | isTrue hd =>
        match decEqL xs ys with
        | isTrue hl => isTrue (by subst he; subst hd; subst hl; rfl)
        | isFalse hl => isFalse (fun h => hl (List.cons.inj h).2)
      | isFalse hd => isFalse (fun h => hd (Prod.mk.inj (List.cons.inj h).1).2)
    else isFalse (fun h => he (Prod.mk.inj (List.cons.inj h).1).1)
end

instance : DecidableEq (WT E) := decEqWT

end DecEq

/-- The child edges of the root. -/
def kids : WT E → List (E × WT E)
  | node cs => cs

mutual
/-- All edge identifiers, in preorder. -/
def edges : WT E → List E
  | node cs => edgesL cs
/-- Forest version. -/
def edgesL : List (E × WT E) → List E
  | [] => []
  | (e, d) :: cs => e :: edges d ++ edgesL cs
end

section Contract

variable (R : E → Prop) [DecidablePred R]

mutual
/-- Contract every edge whose identifier is not in `R`. -/
def contract : WT E → WT E
  | node cs => node (contractL cs)
/-- Forest version. -/
def contractL : List (E × WT E) → List (E × WT E)
  | [] => []
  | (e, d) :: cs =>
      if R e then (e, contract d) :: contractL cs else (contract d).kids ++ contractL cs
end

end Contract

section Map

universe v

variable {E' : Type v}

mutual
/-- Rename the edges. -/
def map (g : E → E') : WT E → WT E'
  | node cs => node (mapL g cs)
/-- Forest version. -/
def mapL (g : E → E') : List (E × WT E) → List (E' × WT E')
  | [] => []
  | (e, d) :: cs => (g e, map g d) :: mapL g cs
end

end Map

section Clus

variable [DecidableEq E] (R : E → Prop) [DecidablePred R] (z : E)

mutual
/-- The node of `contract R W` where the leaf edge `z` hangs (`none` = the root). -/
def clus : WT E → Option E
  | node cs => clusL cs
/-- Forest version. -/
def clusL : List (E × WT E) → Option E
  | [] => none
  | (e, d) :: cs =>
      if e = z then none
      else if z ∈ edges d then (clus d).elim (if R e then some e else none) some
      else clusL cs
end

/-- The node where the leaf `z` hangs, counting `z` itself if it is kept. -/
def clusW (W : WT E) : Option E := if R z then some z else clus R z W

end Clus

end WT

/-- The node of `contract R T` containing the node `o` of `T`. -/
def clusK {E : Type u} [DecidableEq E] (R : E → Prop) [DecidablePred R] (T : WT E) :
    Option E → Option E
  | none => none
  | Option.some e => WT.clusW R e T

end Transmission
