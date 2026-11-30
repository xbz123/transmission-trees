/- The bicentroid check for `k ≤ 11` edges (`native_decide`). -/
import CheckerCore.Bi

namespace Transmission

theorem checkBi_all : (List.range 12).all Chk.checkBiK = true := by native_decide

end Transmission
