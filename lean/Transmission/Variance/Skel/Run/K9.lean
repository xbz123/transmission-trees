/- The finite check for `9` edges (`native_decide`). -/
import CheckerCore.All

namespace Transmission

theorem checkAll_9 : Chk.checkAllK 9 = true := by native_decide

end Transmission
