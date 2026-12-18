import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_1932 : leaves15_1932.layouts = true := leaves15_1932.compact_sound (by decide +kernel)
theorem good_leaves15_1992 : leaves15_1992.layouts = true := leaves15_1992.compact_sound (by decide +kernel)
theorem good_leaves15_2052 : leaves15_2052.layouts = true := leaves15_2052.compact_sound (by decide +kernel)
theorem good_leaves15_2112 : leaves15_2112.layouts = true := leaves15_2112.compact_sound (by decide +kernel)
theorem good_leaves15_2173 : leaves15_2173.layouts = true := leaves15_2173.compact_sound (by decide +kernel)
theorem good_leaves15_2233 : leaves15_2233.layouts = true := leaves15_2233.compact_sound (by decide +kernel)
theorem good_leaves15_2294 : leaves15_2294.layouts = true := leaves15_2294.compact_sound (by decide +kernel)
theorem good_leaves15_2354 : leaves15_2354.layouts = true := leaves15_2354.compact_sound (by decide +kernel)
end T17.Maps.Layers
