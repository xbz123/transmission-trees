/-
  The finite check for a bicentroid (variance proof v2, §7).

  `T ∈ trees K`: the root is `g`, edge `0` (the first root edge) is the central edge `g–h` of
  length `1`; the `h` side is the subtree below edge `0`, the `g` side the other root branches.
  Pair monomials `c` (degrees `0 … 5`) of pairs `(f, e)`, `f` on the `h` side, `e` on the `g` side,
  covering every edge but `0`.  The node functional is computed as in `Check.lean` from the table
  `xbtabRaw` (coefficients at `x_0 = 1`), and the DP lower bound for the midpoint walk (`g` and
  `h` each receive `1/2`; a root with a single child edge may pass any fraction) must be `≥ 0`.
-/
import CheckerCore.All
import CheckerCore.XBTab

namespace Transmission
namespace Chk

open WT

/-! ## The table -/

/-- The table entries of the `ti`-th tree with `j` edges, per node. -/
def entArrB (j ti : Nat) : Array (List (List Nat × Int)) :=
  let ents := xbtabRaw.filter fun x => x.1 == j && x.2.1 == ti
  ((List.range (j + 1)).map fun oi =>
    (ents.filter fun x => x.2.2.1 == oi).map fun x => (x.2.2.2.1, x.2.2.2.2)).toArray

/-- The bicentroid table, by number of edges `j ≤ 6`. -/
def xbtabArr : Array (List (WT Nat × Array (List (List Nat × Int)))) :=
  ((List.range 7).map fun j =>
    (List.range (trees j).length).map fun ti => ((trees j).getD ti (node []), entArrB j ti)).toArray

/-- The data for the support `R` (which contains the central edge `0`). -/
def supInfoB (T : WT Nat) (k : Nat) (R : Nat → Prop) [DecidablePred R] : SupInfo :=
  let Tm := contract R T
  let es := edges Tm
  let U := map (fun e => es.idxOf e) Tm
  ⟨((List.range (k + 1)).map fun o => match clusK R T (nodeOf o) with
      | none => 0
      | some e => es.idxOf e + 1).toArray,
    es, (findTree U (xbtabArr.getD es.length [])).getD #[]⟩

/-- All supports (computed on demand). -/
def supTabB (T : WT Nat) (k : Nat) : Array (Thunk SupInfo) :=
  ((List.range (2 ^ k)).map fun mask =>
    Thunk.mk fun _ => supInfoB T k (fun e => e = 0 ∨ mask.testBit e = true)).toArray

/-- The terms of `a_{c'}`. -/
def aTermsB (sup : Array (Thunk SupInfo)) (k : Nat) (c' : List (Nat × Nat)) :
    List (Int × SupInfo × List Nat) :=
  ((splitsL k (grp c')).eraseDups).filterMap fun m =>
    let N := Nrec 6 c' m
    if N = 0 then none else
      let s := (sup.getD (maskOf m) default).get
      some (N, s, s.es.map fun e => m.getD e 0)

/-! ## The DP for the midpoint walk -/

/-- A root with a single child edge may pass any fraction of its mass. -/
def betaRC : List Rat → Rat
  | [c] => min 0 c
  | l => betaC l

/-- DP value at a root `o` with forest `cs`. -/
def dp1C (a : Option Nat → Rat) (o : Option Nat) (cs : List (Nat × WT Nat)) : Rat :=
  a o + betaRC (dpLC a o cs)

/-- The midpoint walk: `g` (the root, without the central edge) and `h` each get `1/2`. -/
def dpBC (a : Option Nat → Rat) : WT Nat → Rat
  | node [] => 0
  | node ((eh, dh) :: cs) => (dp1C a none cs + dp1C a (some eh) dh.kids) / 2

/-! ## Enumeration and the check -/

/-- The pairs `(f, e)`: `f` on the `h` side, `e` on the `g` side. -/
def crossPairsB : WT Nat → List (Nat × Nat)
  | node [] => []
  | node ((_, dh) :: cs) => (edges dh).flatMap fun f => (edgesL cs).map fun e => (f, e)

/-- The check of one pair monomial. -/
def checkCB (T : WT Nat) (sup : Array (Thunk SupInfo)) (k : Nat) (c : List (Nat × Nat)) : Bool :=
  decide (0 ≤ dpBC (aFun (aTermsB sup k c)) T)

/-- All pair monomials of degree `≤ 5` on one tree. -/
def checkTreeB (k : Nat) (T : WT Nat) : Bool :=
  let sup := supTabB T k
  (List.range 6).all fun r =>
    (genC r (crossPairsB T) (addAt (List.replicate k 0) 0 1)).all (checkCB T sup k)

/-- All plane trees with `k` edges. -/
def checkBiK (k : Nat) : Bool := (trees k).all (checkTreeB k)

/-- Number of pair monomials (statistics). -/
def statsBiK (k : Nat) : Nat :=
  (trees k).foldl (fun a T => a + ((List.range 6).map fun r =>
    (genC r (crossPairsB T) (addAt (List.replicate k 0) 0 1)).length).sum) 0

end Chk
end Transmission
