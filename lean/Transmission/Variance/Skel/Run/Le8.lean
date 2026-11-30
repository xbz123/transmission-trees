/- The finite check for `k ≤ 8` edges (`native_decide`). -/
import CheckerCore.All

namespace Transmission

theorem checkAll_le8 : (List.range 9).all Chk.checkAllK = true := by native_decide

end Transmission
