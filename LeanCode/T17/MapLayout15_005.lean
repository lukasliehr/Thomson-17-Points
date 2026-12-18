import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_2415 : leaves15_2415.layouts = true := leaves15_2415.compact_sound (by decide +kernel)
theorem good_leaves15_2475 : leaves15_2475.layouts = true := leaves15_2475.compact_sound (by decide +kernel)
theorem good_leaves15_2535 : leaves15_2535.layouts = true := leaves15_2535.compact_sound (by decide +kernel)
theorem good_leaves15_2595 : leaves15_2595.layouts = true := leaves15_2595.compact_sound (by decide +kernel)
theorem good_leaves15_2656 : leaves15_2656.layouts = true := leaves15_2656.compact_sound (by decide +kernel)
theorem good_leaves15_2716 : leaves15_2716.layouts = true := leaves15_2716.compact_sound (by decide +kernel)
theorem good_leaves15_2777 : leaves15_2777.layouts = true := leaves15_2777.compact_sound (by decide +kernel)
theorem good_leaves15_2837 : leaves15_2837.layouts = true := leaves15_2837.compact_sound (by decide +kernel)
end T17.Maps.Layers
