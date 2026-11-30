/-
  The finite check of Lemma 6.2 (unique centroid), executable part (no Mathlib; precompiled).

  For a canonically labelled tree `T` (edges `0, …, k − 1` in preorder) and a pair monomial `c`
  (a sorted list of `5` crossing pairs covering all edges):
  * `aTerms`, `aAt`: the node functional `a_{c'}(o)` for all nodes `o` (index `0` = root,
    `e + 1` = lower end of `e`):
      `a_{c'}(o) = Σ_{m split image of c'} N(c', m) · [x^m] Φ_{o_m}(T_m)`,
    `T_m = contract (supp m) T` renamed to positions, `o_m` = the cluster of `o`; the coefficient
    is looked up in the table `xtab` of small trees;
  * `checkC`: `dpv(a_c) + Σ_q min(dpv(a_{c−q}), 0) · w(c − q, q) ≥ 0`.
  The semantics (`aF`, `dpv`, `wgt`) are connected in `Transmission/Variance/Skel/CheckA.lean`.
-/
import CheckerCore.Gen
import CheckerCore.XTab

namespace Transmission
namespace Chk

open WT

/-! ## Rational DP (copy of `beta`, `dpv` over `Rat`) -/

/-- `min_j (c + c_j)/2` (and `0`). -/
def pairMinC (c : Rat) : List Rat → Rat
  | [] => 0
  | d :: ds => min ((c + d) / 2) (pairMinC c ds)

/-- `β(c) = min(0, cᵢ/2, (cᵢ + cⱼ)/2)`. -/
def betaC : List Rat → Rat
  | [] => 0
  | c :: cs => min (betaC cs) (min (c / 2) (pairMinC c cs))

mutual
/-- DP value. -/
def dpvC {E : Type} (a : Option E → Rat) (o : Option E) : WT E → Rat
  | node cs => a o + betaC (dpLC a o cs)
/-- The children's values relative to `a o`. -/
def dpLC {E : Type} (a : Option E → Rat) (o : Option E) : List (E × WT E) → List Rat
  | [] => []
  | (e, d) :: cs => (dpvC a (some e) d - a o) :: dpLC a o cs
end

/-! ## Exponent vectors and pairs -/

/-- `m[i] += a`. -/
def addAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, 0, a => (x + a) :: xs
  | x :: xs, i + 1, a => x :: addAt xs i a

/-- `m[i] -= 1`. -/
def decAt : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, 0 => (x - 1) :: xs
  | x :: xs, i + 1 => x :: decAt xs i

/-- The first index with a nonzero entry. -/
def firstPos : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => if x = 0 then firstPos xs (i + 1) else some i

/-- `[q.1 = e] + [q.2 = e]`. -/
def pwI (e : Nat) (q : Nat × Nat) : Int :=
  (if q.1 = e then 1 else 0) + (if q.2 = e then 1 else 0)

/-- `N(c, m)` = coefficient of `y^c` in `Π_e σ_e^{m_e}`, by the split recursion
(`c` as a list of pairs with repetitions; `fuel ≥ deg m`). -/
def Nrec : Nat → List (Nat × Nat) → List Nat → Int
  | fuel, cl, m =>
    match firstPos m 0 with
    | none => if cl.isEmpty then 1 else 0
    | some e =>
      match fuel with
      | 0 => 0
      | f + 1 => (cl.eraseDups.map fun q =>
          if pwI e q = 0 then 0 else pwI e q * Nrec f (cl.erase q) (decAt m e)).sum

/-- The distinct pairs with multiplicities. -/
def grp (c : List (Nat × Nat)) : List ((Nat × Nat) × Nat) :=
  c.eraseDups.map fun q => (q, c.count q)

/-- All split images (exponent vectors of length `k`). -/
def splitsL (k : Nat) : List ((Nat × Nat) × Nat) → List (List Nat)
  | [] => [List.replicate k 0]
  | (q, n) :: g => (splitsL k g).flatMap fun m =>
      (List.range (n + 1)).map fun s => addAt (addAt m q.1 s) q.2 (n - s)

/-! ## The table of small trees -/

/-- The table entries of the `ti`-th tree with `j` edges, per node. -/
def entArr (j ti : Nat) : Array (List (List Nat × Int)) :=
  let ents := xtabRaw.filter fun x => x.1 == j && x.2.1 == ti
  ((List.range (j + 1)).map fun oi =>
    (ents.filter fun x => x.2.2.1 == oi).map fun x => (x.2.2.2.1, x.2.2.2.2)).toArray

/-- `xtab[j]`: the trees with `j` edges and, per node, the nonzero coefficients. -/
def xtabArr : Array (List (WT Nat × Array (List (List Nat × Int)))) :=
  ((List.range 6).map fun j =>
    (List.range (trees j).length).map fun ti => ((trees j).getD ti (node []), entArr j ti)).toArray

/-- Look up a tree. -/
def findTree (U : WT Nat) : List (WT Nat × Array (List (List Nat × Int))) →
    Option (Array (List (List Nat × Int)))
  | [] => none
  | (t, a) :: ts => if t = U then some a else findTree U ts

/-- Look up an exponent vector. -/
def findM (um : List Nat) : List (List Nat × Int) → Int
  | [] => 0
  | (v, x) :: l => if v = um then x else findM um l

/-! ## Node functionals -/

/-- The node of an index (`0` = root). -/
def nodeOf (o : Nat) : Option Nat := if o = 0 then none else some (o - 1)

/-- Per support set: the cluster index of every node of `T`, the kept edges, and the table
entries of the renamed contraction (per node of the contraction). -/
structure SupInfo where
  clu : Array Nat
  es : List Nat
  arr : Array (List (List Nat × Int))

instance : Inhabited SupInfo := ⟨⟨#[], [], #[]⟩⟩

/-- The data for the support `R`. -/
def supInfo (T : WT Nat) (k : Nat) (R : Nat → Prop) [DecidablePred R] : SupInfo :=
  let Tm := contract R T
  let es := edges Tm
  let U := map (fun e => es.idxOf e) Tm
  ⟨((List.range (k + 1)).map fun o => match clusK R T (nodeOf o) with
      | none => 0
      | some e => es.idxOf e + 1).toArray,
    es, (findTree U (xtabArr.getD es.length [])).getD #[]⟩

/-- The bit mask of the support of `m`. -/
def maskOf : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = 0 then 0 else 1) + 2 * maskOf xs

/-- All supports. -/
def supTab (T : WT Nat) (k : Nat) : Array SupInfo :=
  ((List.range (2 ^ k)).map fun mask => supInfo T k (fun e => mask.testBit e = true)).toArray

/-- The terms of `a_{c'}`: per split image `m` with `N(c', m) ≠ 0`, the value `N(c', m)`, the
support data and the exponents on the kept edges. -/
def aTerms (sup : Array SupInfo) (k : Nat) (c' : List (Nat × Nat)) :
    List (Int × SupInfo × List Nat) :=
  ((splitsL k (grp c')).eraseDups).filterMap fun m =>
    let N := Nrec 6 c' m
    if N = 0 then none else
      let s := sup.getD (maskOf m) default
      some (N, s, s.es.map fun e => m.getD e 0)

/-- `a_{c'}` at the node with index `o`. -/
def aAt (ts : List (Int × SupInfo × List Nat)) (o : Nat) : Int :=
  (ts.map fun t => t.1 * findM t.2.2 (t.2.1.arr.getD (t.2.1.clu.getD o 0) [])).sum

/-- As a function on nodes. -/
def aFun (ts : List (Int × SupInfo × List Nat)) : Option Nat → Rat
  | none => (aAt ts 0 : Rat)
  | some e => (aAt ts (e + 1) : Rat)

/-- The absorption weight `|q ∩ E(b)| / |E(b)|`. -/
def wgtC (b : List (Nat × Nat)) (q : Nat × Nat) : Rat :=
  let es := (b.flatMap fun p => [p.1, p.2]).eraseDups
  (((es.map fun e => pwI e q).sum : Int) : Rat) / (es.length : Rat)

/-- The check of one pair monomial. -/
def checkC (T : WT Nat) (sup : Array SupInfo) (k : Nat) (c : List (Nat × Nat)) : Bool :=
  decide (0 ≤ dpvC (aFun (aTerms sup k c)) none T +
    (c.eraseDups.map fun q =>
      min (dpvC (aFun (aTerms sup k (c.erase q))) none T) 0 * wgtC (c.erase q) q).sum)

/-! ## Enumeration -/

/-- Pair monomials: sorted lists of `r` pairs from `ps` (with repetition) covering all edges;
`cov` counts the coverage so far. -/
def genC : Nat → List (Nat × Nat) → List Nat → List (List (Nat × Nat))
  | 0, _, cov => if cov.all (· != 0) then [[]] else []
  | r + 1, ps, cov =>
    if 2 * (r + 1) < cov.countP (· == 0) then [] else
    (List.range ps.length).flatMap fun i =>
      match ps.drop i with
      | [] => []
      | q :: rest => (genC r (q :: rest) (addAt (addAt cov q.1 1) q.2 1)).map (q :: ·)

/-- The edges of the root branches. -/
def rootBr (T : WT Nat) : List (List Nat) := T.kids.map fun p => p.1 :: edges p.2

/-- The crossing pairs (earlier branch first). -/
def crossPairs (T : WT Nat) : List (Nat × Nat) :=
  let bs := rootBr T
  (List.range bs.length).flatMap fun i => (List.range bs.length).flatMap fun j =>
    if i < j then (bs.getD i []).flatMap fun x => (bs.getD j []).map fun y => (x, y) else []

/-- Lexicographic `≥`. -/
def lexGe : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => if x = y then lexGe xs ys else y < x

mutual
/-- The shape code. -/
def code : WT Nat → List Nat
  | node cs => 1 :: (codeL cs ++ [0])
/-- Forest version. -/
def codeL : List (Nat × WT Nat) → List Nat
  | [] => []
  | (_, d) :: cs => code d ++ codeL cs
end

mutual
/-- Children sorted by nonincreasing code at every node. -/
def canonT : WT Nat → Bool
  | node cs => canonL none cs
/-- Forest version (`prev` = code of the previous sibling). -/
def canonL : Option (List Nat) → List (Nat × WT Nat) → Bool
  | _, [] => true
  | prev, (_, d) :: cs =>
    canonT d && (match prev with | none => true | some p => lexGe p (code d)) &&
      canonL (some (code d)) cs
end

/-- All pair monomials on one tree. -/
def checkTree (k : Nat) (T : WT Nat) : Bool :=
  let sup := supTab T k
  (genC 5 (crossPairs T) (List.replicate k 0)).all (checkC T sup k)

/-- All canonical trees with `k` edges. -/
def checkK (k : Nat) : Bool :=
  (trees k).all fun T => !(canonT T && decide (2 ≤ T.kids.length)) || checkTree k T

/-- Statistics: (trees, monomials). -/
def statsK (k : Nat) : Nat × Nat :=
  (trees k).foldl (fun (a : Nat × Nat) T =>
    if canonT T && decide (2 ≤ T.kids.length) then
      (a.1 + 1, a.2 + (genC 5 (crossPairs T) (List.replicate k 0)).length)
    else a) (0, 0)

end Chk
end Transmission
