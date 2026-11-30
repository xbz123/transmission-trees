/-
  The finite check over all plane trees (no canonical-order filter), so that no
  children-reordering invariance is needed in the soundness proof.
-/
import CheckerCore.Check

namespace Transmission
namespace Chk

open WT

/-- Every plane tree with edges `0, …, k − 1` (preorder) and at least two root branches
passes the check. -/
def checkAllK (k : Nat) : Bool :=
  (trees k).all fun T => !decide (2 ≤ T.kids.length) || checkTree k T

end Chk
end Transmission
