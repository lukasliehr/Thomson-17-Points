import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_2898 : leaves15_2898.layouts = true := leaves15_2898.compact_sound (by decide +kernel)
theorem good_leaves15_2958 : leaves15_2958.layouts = true := leaves15_2958.compact_sound (by decide +kernel)
theorem good_leaves15_3018 : leaves15_3018.layouts = true := leaves15_3018.compact_sound (by decide +kernel)
theorem good_leaves15_3078 : leaves15_3078.layouts = true := leaves15_3078.compact_sound (by decide +kernel)
theorem good_leaves15_3139 : leaves15_3139.layouts = true := leaves15_3139.compact_sound (by decide +kernel)
theorem good_leaves15_3199 : leaves15_3199.layouts = true := leaves15_3199.compact_sound (by decide +kernel)
theorem good_leaves15_3260 : leaves15_3260.layouts = true := leaves15_3260.compact_sound (by decide +kernel)
theorem good_leaves15_3320 : leaves15_3320.layouts = true := leaves15_3320.compact_sound (by decide +kernel)
end T17.Maps.Layers
