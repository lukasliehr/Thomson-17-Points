import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_12563 : leaves15_12563.layouts = true := leaves15_12563.compact_sound (by decide +kernel)
theorem good_leaves15_12623 : leaves15_12623.layouts = true := leaves15_12623.compact_sound (by decide +kernel)
theorem good_leaves15_12683 : leaves15_12683.layouts = true := leaves15_12683.compact_sound (by decide +kernel)
theorem good_leaves15_12743 : leaves15_12743.layouts = true := leaves15_12743.compact_sound (by decide +kernel)
theorem good_leaves15_12804 : leaves15_12804.layouts = true := leaves15_12804.compact_sound (by decide +kernel)
theorem good_leaves15_12864 : leaves15_12864.layouts = true := leaves15_12864.compact_sound (by decide +kernel)
theorem good_leaves15_12925 : leaves15_12925.layouts = true := leaves15_12925.compact_sound (by decide +kernel)
theorem good_leaves15_12985 : leaves15_12985.layouts = true := leaves15_12985.compact_sound (by decide +kernel)
end T17.Maps.Layers
