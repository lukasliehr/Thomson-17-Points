import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_0 : leaves15_0.layouts = true := leaves15_0.compact_sound (by decide +kernel)
theorem good_leaves15_60 : leaves15_60.layouts = true := leaves15_60.compact_sound (by decide +kernel)
theorem good_leaves15_120 : leaves15_120.layouts = true := leaves15_120.compact_sound (by decide +kernel)
theorem good_leaves15_180 : leaves15_180.layouts = true := leaves15_180.compact_sound (by decide +kernel)
theorem good_leaves15_241 : leaves15_241.layouts = true := leaves15_241.compact_sound (by decide +kernel)
theorem good_leaves15_301 : leaves15_301.layouts = true := leaves15_301.compact_sound (by decide +kernel)
theorem good_leaves15_362 : leaves15_362.layouts = true := leaves15_362.compact_sound (by decide +kernel)
theorem good_leaves15_422 : leaves15_422.layouts = true := leaves15_422.compact_sound (by decide +kernel)
end T17.Maps.Layers
