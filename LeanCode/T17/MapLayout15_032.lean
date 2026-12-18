import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_15463 : leaves15_15463.layouts = true := leaves15_15463.compact_sound (by decide +kernel)
theorem good_leaves15_15523 : leaves15_15523.layouts = true := leaves15_15523.compact_sound (by decide +kernel)
theorem good_leaves15_15583 : leaves15_15583.layouts = true := leaves15_15583.compact_sound (by decide +kernel)
theorem good_leaves15_15643 : leaves15_15643.layouts = true := leaves15_15643.compact_sound (by decide +kernel)
theorem good_leaves15_15704 : leaves15_15704.layouts = true := leaves15_15704.compact_sound (by decide +kernel)
theorem good_leaves15_15764 : leaves15_15764.layouts = true := leaves15_15764.compact_sound (by decide +kernel)
theorem good_leaves15_15825 : leaves15_15825.layouts = true := leaves15_15825.compact_sound (by decide +kernel)
theorem good_leaves15_15885 : leaves15_15885.layouts = true := leaves15_15885.compact_sound (by decide +kernel)
end T17.Maps.Layers
