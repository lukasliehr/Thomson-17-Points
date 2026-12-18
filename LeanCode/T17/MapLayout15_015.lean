import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_7247 : leaves15_7247.layouts = true := leaves15_7247.compact_sound (by decide +kernel)
theorem good_leaves15_7307 : leaves15_7307.layouts = true := leaves15_7307.compact_sound (by decide +kernel)
theorem good_leaves15_7368 : leaves15_7368.layouts = true := leaves15_7368.compact_sound (by decide +kernel)
theorem good_leaves15_7428 : leaves15_7428.layouts = true := leaves15_7428.compact_sound (by decide +kernel)
theorem good_leaves15_7489 : leaves15_7489.layouts = true := leaves15_7489.compact_sound (by decide +kernel)
theorem good_leaves15_7549 : leaves15_7549.layouts = true := leaves15_7549.compact_sound (by decide +kernel)
theorem good_leaves15_7610 : leaves15_7610.layouts = true := leaves15_7610.compact_sound (by decide +kernel)
theorem good_leaves15_7670 : leaves15_7670.layouts = true := leaves15_7670.compact_sound (by decide +kernel)
end T17.Maps.Layers
