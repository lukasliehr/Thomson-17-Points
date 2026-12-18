import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_24643 : leaves15_24643.layouts = true := leaves15_24643.compact_sound (by decide +kernel)
theorem good_leaves15_24703 : leaves15_24703.layouts = true := leaves15_24703.compact_sound (by decide +kernel)
theorem good_leaves15_24764 : leaves15_24764.layouts = true := leaves15_24764.compact_sound (by decide +kernel)
theorem good_leaves15_24824 : leaves15_24824.layouts = true := leaves15_24824.compact_sound (by decide +kernel)
theorem good_leaves15_24885 : leaves15_24885.layouts = true := leaves15_24885.compact_sound (by decide +kernel)
theorem good_leaves15_24945 : leaves15_24945.layouts = true := leaves15_24945.compact_sound (by decide +kernel)
theorem good_leaves15_25006 : leaves15_25006.layouts = true := leaves15_25006.compact_sound (by decide +kernel)
theorem good_leaves15_25066 : leaves15_25066.layouts = true := leaves15_25066.compact_sound (by decide +kernel)
end T17.Maps.Layers
