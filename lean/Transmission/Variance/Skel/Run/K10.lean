/- The finite check for `10` edges (`native_decide`). -/
import CheckerCore.All

namespace Transmission

theorem checkAll_10 : Chk.checkAllK 10 = true := by native_decide

end Transmission
